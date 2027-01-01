"""Compare one typed edit. Replay witnesses on a fresh explicit row model."""

from dataclasses import dataclass
from pathlib import Path

from rbo_verifier import verify
from rbo_verifier.deadline import ConstructionTimeout, construction_deadline
from rbo_verifier.errors import SchemaMismatch
from rbo_verifier.ir import ResultObservation, Snapshot
from rbo_verifier.lookup_samples import lookup_difference
from rbo_verifier.row_samples import join_sample

from .corpus import OfflineError
from .mutation_inputs import Mutation


@dataclass(frozen=True)
class Trial:
    before: Snapshot
    mutant: Mutation
    observation: Snapshot | ResultObservation
    solver: Path
    timeout_ms: int
    endpoint: bool = False

    def _build(self, rows, explicit, structural):
        with construction_deadline(self.timeout_ms):
            if self.endpoint:
                return verify.build_problem(self.before, self.mutant.after, rows, self.timeout_ms,
                                            use_physical_congruence=True, explicit_rows=explicit)
            return verify.build_transformation_pair_problem(
                self.before, self.mutant.after, rows, self.timeout_ms, observation_snapshot=self.observation,
                explicit_rows=explicit, structural_only=structural)

    def evaluate(self, rows, *, explicit=False, structural=False, candidate=None):
        """None means no structural certificate applies. Failures are verdicts."""
        try:
            if candidate is not None and explicit and not self.endpoint:
                return verify.replay_transformation_input(
                    self.before, self.mutant.after, rows, self.solver,
                    candidate["witness"], candidate.get("parameters"), observation_snapshot=self.observation,
                    timeout_ms=self.timeout_ms, construction_timeout_ms=self.timeout_ms,
                ).to_json()
            problem = self._build(rows, explicit, structural)
            if problem is None:
                return None
            if explicit and problem.proof_method:
                return {"status": "UNSUPPORTED", "reason": "explicit row model unavailable"}
            if candidate is not None:
                if problem.list_parameters:
                    return {"status": "UNKNOWN", "reason": "list parameter replay unavailable"}
                return verify.replay_input(problem, self.solver, candidate["witness"], candidate.get("parameters"),
                                           timeout_ms=self.timeout_ms).to_json()
            result = verify.solve(problem, self.solver, rows, self.timeout_ms).to_json()
            if problem.proof_method:
                result["proof_method"] = problem.proof_method
            return result
        except ConstructionTimeout:
            return {"status": "UNKNOWN", "reason": "construction timeout"}
        except SchemaMismatch as error:
            return {"status": "SCHEMA_MISMATCH", "reason": str(error)}
        except (ValueError, OfflineError) as error:
            return {"status": "UNSUPPORTED", "reason": str(error)}

    def compare(self, rows, *, primary=None, fixed_input=None):
        if primary is None:
            primary = self.evaluate(rows)
        raw = self.evaluate(rows, explicit=True)
        mutant = self.mutant
        response = {"kind": mutant.kind, "node": mutant.node, "change": mutant.detail,
                    "verdict": primary, "explicit": raw}
        # SAT may arrive before the deadline but the model may arrive too late.
        # Replay the first available model. Never replace a failed replay with another.
        for source in ("verdict", "explicit"):
            candidate = response[source]
            if candidate["status"] != "COUNTEREXAMPLE" or candidate.get("witness") is None:
                continue
            response["replay_source"] = source
            replay = self.evaluate(rows, explicit=True, candidate=candidate)
            response["replay"] = replay["status"]
            if "witness_routing" in replay:
                response["replay_routing"] = replay["witness_routing"]
            break
        if fixed_input is not None:
            response["fixed_replay"] = self.evaluate(rows, explicit=True, candidate={"witness": fixed_input})
        return response

    def sample(self, rows):
        """Seek a small difference first. Only the requested bound can settle agreement."""
        proof = self.evaluate(rows, structural=True)
        if proof is not None and proof["status"] == "VERIFIED_BOUNDED":
            return self.compare(rows, primary=proof)
        if not self.endpoint:
            hit = lookup_difference((self.before, self.mutant.after), rows, self.solver,
                                    self.observation, self.timeout_ms // 3)
            if hit is not None:
                return self.compare(hit.row_bound, primary=hit.to_json())
        attempts = []
        subset = join_sample((self.before, self.mutant.after), rows)
        for size in (1, subset):
            if size is None or size == rows:
                continue
            verdict = self.evaluate(size)
            if verdict["status"] == "COUNTEREXAMPLE":
                result = self.compare(size, primary=verdict)
                break
            attempts.append(verdict)
        else:
            result = self.compare(rows)
        if attempts:
            result["probes"] = attempts
        return result


def check(before, mutant, observation, rows, solver, timeout_ms, *, endpoint=False, fixed_input=None):
    """Check normally, then compare against a fresh explicit row model."""
    return Trial(before, mutant, observation, solver, timeout_ms, endpoint).compare(rows, fixed_input=fixed_input)


def outcome(row):
    fast, explicit = row["verdict"]["status"], row["explicit"]["status"]
    if {fast, explicit} == {"VERIFIED_BOUNDED", "COUNTEREXAMPLE"}:
        return "CONFLICT"
    if "COUNTEREXAMPLE" in (fast, explicit):
        if row.get("replay") != "COUNTEREXAMPLE":
            return "UNCONFIRMED"
        return "DETECTED" if fast == "COUNTEREXAMPLE" else "MISSED"
    if fast == explicit == "VERIFIED_BOUNDED":
        return "EQUIVALENT"
    return "INCONCLUSIVE"
