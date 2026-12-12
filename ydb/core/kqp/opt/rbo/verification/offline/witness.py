"""Pin the explicit row model to a concrete solver witness for offline replay."""

from .corpus import OfflineError


def bind_witness(problem, tables):
    """Constrain the fresh database to every present row, NULL and concrete field."""
    from rbo_verifier import smt
    from rbo_verifier.types import family

    if tables.keys() != problem.witness.keys():
        raise OfflineError("witness and captured catalog differ")
    script = problem.script
    for name, slots in problem.witness.items():
        rows = tables[name]
        if len(rows) > len(slots):
            raise OfflineError(f"too many witness rows for {name}")
        for i, slot in enumerate(slots):
            if i >= len(rows):
                script.assert_global(smt.not_(slot.present))
                continue
            row = rows[i]
            if not isinstance(row, dict) or row.keys() != slot.cells.keys():
                raise OfflineError(f"witness schema mismatch in {name}")
            script.assert_global(slot.present)
            for column, cell in slot.cells.items():
                value = row[column]
                if value is None:
                    script.assert_global(cell.is_null)
                    continue
                script.assert_global(smt.not_(cell.is_null))
                kind = family(cell.type)
                if kind == "string" and type(value) is str:
                    term = script.string_atom(value)
                elif kind == "bool" and type(value) is bool:
                    term = smt.TRUE if value else smt.FALSE
                elif kind in {"int", "date", "atom"} and type(value) is int:
                    term = smt.int_value(value)
                else:
                    raise OfflineError(f"unexpected witness type for {name}.{column}")
                script.assert_global(smt.eq(cell.value, term))
