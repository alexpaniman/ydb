"""Use the same parser and proof engine as the source-tree commands."""

import sys


def main(args):
    if args[:1] == ["--native-condition"]:
        import argparse
        from native_adapter.cli import main as native
        from rbo_verifier.conditions import INPUT_CHECKS
        parser = argparse.ArgumentParser(description="Recheck the input condition named in a verdict.")
        parser.add_argument("command", choices=tuple(INPUT_CHECKS))
        parser.add_argument("options", nargs=argparse.REMAINDER)
        check = parser.parse_args(args[1:])
        return native([check.command, *check.options])

    modes = {"--native": "verify", "--native-endpoint": "verify-endpoint", "--native-corpus": "verify-corpus"}
    if args and args[0] in modes:
        from native_adapter.cli import main as native
        return native([modes[args[0]], *args[1:]])

    from rbo_verifier.cli import main as semantic
    if args in (["--help"], ["-h"]):
        print("For captured optimizer plans, put --native or --native-endpoint first.\n"
              "Use --native --help for rewrite checks or --native-endpoint --help for execution plans.\n"
              "Use --native-corpus --help to check a batch of imported rewrites.\n"
              "Use --native-condition --help to check a conditional proof.\n"
              "The default input format is a semantic snapshot.\n")
    return semantic(args)


raise SystemExit(main(sys.argv[1:]))
