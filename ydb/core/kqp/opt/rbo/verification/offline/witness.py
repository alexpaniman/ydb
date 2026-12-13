"""Pin the explicit row model to a concrete solver witness for offline replay."""

from .corpus import OfflineError


def bind_witness(problem, tables, parameters=None):
    """Constrain every row and scalar parameter before sealing string order."""
    from rbo_verifier import smt
    from rbo_verifier.ir import BINARY64_SEMANTIC_MODE, SnapshotError, binary64_literal_bits
    from rbo_verifier.types import family, is_decimal_type

    if tables.keys() != problem.witness.keys():
        raise OfflineError("witness and captured catalog differ")
    if parameters is None:
        parameters = {}
    if problem.list_parameters or not isinstance(parameters, dict) or parameters.keys() != problem.parameters.keys():
        raise OfflineError("witness must supply exactly the captured scalar parameters")
    script = problem.script

    def bind(cell, value, label):
        if value is None:
            if cell.is_null == smt.FALSE:
                raise OfflineError(f"NULL witness for required {label}")
            script.assert_global(cell.is_null)
            return
        script.assert_global(smt.not_(cell.is_null))
        kind = family(cell.type)
        if kind == "string" and type(value) is str:
            # A fresh model may need more ranks between the old inputs.
            term = script.string_atom(value)
        elif kind == "bool" and type(value) is bool:
            term = smt.bool_value(value)
        elif cell.type == "Double" and problem.semantic_mode == BINARY64_SEMANTIC_MODE:
            try:
                term = smt.int_value(binary64_literal_bits(value, label))
            except SnapshotError as error:
                raise OfflineError(str(error)) from error
        elif (kind in {"int", "date"} or is_decimal_type(cell.type)) and type(value) is int:
            term = smt.int_value(value)
        else:
            raise OfflineError(f"unexpected witness type for {label}")
        script.assert_global(smt.eq(cell.value, term))

    for name, parameter in problem.parameters.items():
        bind(parameter, parameters[name], name)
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
                bind(cell, row[column], f"{name}.{column}")
