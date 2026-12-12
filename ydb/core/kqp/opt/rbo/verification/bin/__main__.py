"""Use the same parser and proof engine as the source-tree commands."""

import sys


def main(args):
    modes = {"--native": "verify", "--native-endpoint": "verify-endpoint"}
    if args and args[0] in modes:
        from native_adapter.cli import main as native
        return native([modes[args[0]], *args[1:]])

    from rbo_verifier.cli import main as semantic
    if args in (["--help"], ["-h"]):
        print("For captured optimizer plans, put --native or --native-endpoint first.\n"
              "Use --native --help for rewrite checks or --native-endpoint --help for execution plans.\n"
              "The default input format is a semantic snapshot.\n")
    return semantic(args)


raise SystemExit(main(sys.argv[1:]))
