"""Lower exactly the saved bytes for one logical comparison role."""

from native_adapter.cli import load_for_verification

from .corpus import OfflineError, relative_file


def load_role(root, case, role, *, explicit=False):
    entry = case["inputs"][role]
    path = relative_file(root, entry["path"])
    try:
        plan, sha = load_for_verification(path, observation=role == "observation", explicit_rows=explicit)
    except ValueError:
        if explicit:
            raise
        plan, sha = load_for_verification(path, observation=role == "observation", explicit_rows=True)
    if sha != entry["sha256"]:
        raise OfflineError(f"{role} archive changed while loading the logical case")
    return plan
