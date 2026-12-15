"""Reproduce the ColumnShard REGEXP result with both pushdown settings."""
import argparse
import re
import subprocess
from pathlib import Path


def check(root, out, *, new, push, pattern="(", version=202603):
    tool = root / "ydb/tests/tools/kqprun"
    config = (tool / "configuration/app_config.conf").read_text()
    fields = {
        "AllowOlapDataQuery": "true", "DefaultLangVer": str(version),
        "EnableNewRBO": str(new).lower(), "BackportMode": "All",
        "EnableFallbackToYqlOptimizer": "false", "EnableFallbackOnRowTables": "false",
        "EnableFallbackOnDML": "false",
    }
    for field in fields:
        config = re.sub(rf"^  {field}:.*\n", "", config, flags=re.MULTILINE)
    config = config.replace("TableServiceConfig {", "TableServiceConfig {\n" +
                            "\n".join(f"  {k}: {v}" for k, v in fields.items()))
    run = out / (f"{'new' if new else 'legacy'}-{'on' if push else 'off'}-" +
                 f"{version}-{'invalid' if pattern == '(' else 'valid'}")
    run.mkdir(parents=True, exist_ok=False)
    (run / "config.conf").write_text(config)
    (run / "schema.sql").write_text(
        'CREATE TABLE `/Root/t` (id Int64 NOT NULL, s String, PRIMARY KEY (id)) WITH (STORE=COLUMN);\n')
    (run / "seed.sql").write_text("UPSERT INTO `/Root/t` (id, s) VALUES (1l, 'foo');\n")
    (run / "query.sql").write_text(
        f'PRAGMA Kikimr.OptEnableOlapPushdownRegexp = "{str(push).lower()}";\n' +
        f"SELECT id FROM `/Root/t` WHERE s REGEXP '{pattern}';\n")
    with (run / "log.txt").open("w") as log:
        proc = subprocess.run([
            tool / "kqprun", "--app-config", "config.conf", "--scheme-query", "schema.sql",
            "--script-query", "seed.sql", "--script-query", "query.sql", "-C", "query", "-C", "query",
            "--node-count", "1", "--stats-mode", "none", "--stats-mode", "profile",
            "--plan-format", "json", "--script-plan-file", "/dev/null", "--script-plan-file", "plan.json",
            "--result-file", "result.txt", "--result-format", "full-proto",
        ], cwd=run, stdout=log, stderr=subprocess.STDOUT, timeout=100)
    if proc.returncode:
        msg = (run / "log.txt").read_text()
        if 'Regexp compilation failed' not in msg or 'missing ): (' not in msg:
            raise RuntimeError(msg[-1000:])
        result = "Regexp compilation failed"
    else:
        response = (run / "result.txt").read_text()
        assert 'name: "id"' in response, response
        result = list(map(int, re.findall(r"int64_value: (-?\d+)", response)))
    print(run.name, result, flush=True)
    return result

if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("root", type=Path, help="YDB source tree with a built kqprun")
    cli.add_argument("output", type=Path, help="Directory for SQL, logs and plans")
    cli.add_argument("--controls", action="store_true", help="Also test a valid pattern and the language-version boundary")
    args = cli.parse_args()
    modes = [(202603, "(")]
    if args.controls:
        modes += [(202603, "foo"), (202502, "("), (202503, "(")]
    for version, pattern in modes:
        for new in (True, False):
            for push in (True, False):
                check(args.root.resolve(), args.output.resolve(), new=new, push=push, pattern=pattern, version=version)
