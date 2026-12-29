"""Named assumptions shared by native commands, nested proofs and the reference.

An input condition constrains rows of the before plan or the corresponding
Initial slot of a buffered capture. A schedule condition relates executions
of both plans. Neither one can replace an unconditional comparison.
"""

from __future__ import annotations

from enum import Enum, unique
from types import MappingProxyType
from typing import Literal

from .errors import VerificationError


AVG_INPUT_CONDITION = "integral_avg_final_mean_v2"
DEVIATION_INPUT_CONDITION = "integral_sample_deviation_v1"
CONCAT_INPUT_CONDITION = "concat_row_bytes_v1"
REDUCTION_SCHEDULES = "joint_reduction_schedules_v1"
DOUBLE_SCHEDULES = "joint_double_reduction_schedules_v1"


@unique
class Condition(Enum):
    """The command, evidence field, premise and any versioned contracts."""

    GROUP = (
        "verify-group-bound", "aggregates",
        "Each reported input group has at most --max-group-rows rows.",
    )
    SCALAR = (
        "verify-scalar-lookups", "scalar_lookups",
        "Each reported Initial scalar lookup returns at most one row.",
    )
    AVERAGE = (
        "verify-avg-inputs", "average_inputs",
        "Each reported integral AVG group satisfies the input check for an order-independent final mean.",
        AVG_INPUT_CONDITION,
    )
    MOMENT = (
        "verify-moment-inputs", "moment_inputs",
        "Each reported integral AVG and sample standard deviation group passes its stability check.",
        AVG_INPUT_CONDITION, DEVIATION_INPUT_CONDITION,
    )
    CONCAT = (
        "verify-concat-inputs", "concat_inputs",
        "Each reported Concat input row fits the byte limit including literals and repeated arguments.",
        CONCAT_INPUT_CONDITION,
    )
    SCHEDULE = (
        "verify-reduction-schedules", "matched_reductions",
        "Both plans admit the same joint choices for all matched reductions and uses.",
        REDUCTION_SCHEDULES, DOUBLE_SCHEDULES,
    )

    @property
    def command(self) -> str:
        return self.value[0]

    @property
    def premise(self) -> str:
        return self.value[2]

    @property
    def contracts(self) -> tuple[str, ...]:
        return self.value[3:]

    @property
    def accepts_pair(self) -> bool:
        return self is not Condition.SCALAR

    @property
    def accepts_capture(self) -> bool:
        return self is not Condition.SCHEDULE

    @property
    def moments(self) -> bool:
        return self in (Condition.AVERAGE, Condition.MOMENT)

    @property
    def initial_field(self) -> str:
        if not self.accepts_capture:
            raise ValueError("a schedule condition has no Initial slot premise")
        return "initial_" + self.value[1]

    @property
    def pair_field(self) -> str:
        if not self.accepts_pair:
            raise ValueError("a scalar lookup condition requires a capture")
        return self.value[1] if self is Condition.SCHEDULE else "before_" + self.value[1]

    def validate_limit(self, group_limit: int | None) -> None:
        from .bounds import validate_group_limit

        if self is Condition.GROUP:
            validate_group_limit(group_limit)
        elif group_limit is not None:
            raise VerificationError("only a group check can assume a group row limit")

    def assumptions(self, *, pair: bool, group_limit: int | None = None, schedule: str | None = None) -> list[dict]:
        """Locate the exact sites for this conditional claim without duplicating them."""
        self.validate_limit(group_limit)
        sites = self.pair_field if pair else "results[]." + self.initial_field
        fields = {"kind": self.command, "premise": self.premise, "sites": sites}
        if self is Condition.GROUP:
            return [{**fields, "max_group_rows": group_limit}]
        if self is Condition.SCHEDULE:
            if schedule not in self.contracts:
                raise VerificationError("a schedule claim needs its exact matching contract")
            return [{**fields, "schedule_condition": schedule}]
        return [{**fields, **self.input_metadata()}]

    def input_metadata(self) -> dict:
        """Fixed premises that both the standalone and nested checks can report."""
        if self is Condition.SCALAR:
            return {"max_initial_scalar_rows": 1}
        if self is Condition.MOMENT:
            return {"input_conditions": {"avg": AVG_INPUT_CONDITION, "stddev_samp": DEVIATION_INPUT_CONDITION}}
        if self in (Condition.AVERAGE, Condition.CONCAT):
            return {"input_condition": self.contracts[0]}
        raise ValueError("a group limit or schedule needs the actual comparison settings")


INPUT_CHECKS = MappingProxyType({check.command: check for check in Condition})


def slot_status(
    slots: list[dict], count: int, condition: Condition | None = None,
) -> Literal["VERIFIED_BOUNDED", "VERIFIED_BOUNDED_CONDITIONAL", "UNKNOWN"]:
    """Every result must prove under the intersection of its reported premises.

    An empty list of premises on a proved slot means its check succeeded
    unconditionally. A requested group bound always remains a premise.
    """
    if type(count) is not int or count < 1 or not isinstance(slots, list) or len(slots) != count:
        raise VerificationError("expected one check per result slot")
    field = condition.initial_field if condition is not None else None
    fields = {"result_ordinal", "proved"}
    if field is not None:
        fields.add(field)
    proved = True
    conditional = condition is Condition.GROUP
    for index, slot in enumerate(slots):
        if (not isinstance(slot, dict) or slot.keys() != fields
                or type(slot["result_ordinal"]) is not int or slot["result_ordinal"] != index
                or type(slot["proved"]) is not bool):
            raise VerificationError(f"invalid proof record for result slot {index}")
        if not slot["proved"]:
            proved = False
        elif field is not None:
            inputs = slot[field]
            if not isinstance(inputs, list) or not all(isinstance(item, dict) for item in inputs):
                raise VerificationError(f"invalid {field} for result slot {index}")
            conditional |= bool(inputs)
    if not proved:
        return "UNKNOWN"
    return "VERIFIED_BOUNDED_CONDITIONAL" if conditional else "VERIFIED_BOUNDED"
