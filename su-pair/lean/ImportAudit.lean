/-
Audit the axiom dependencies of FirstFoot and its project imports.
Run lake build FirstFoot ProofAudit followed by lake env lean ImportAudit.lean.
Use leanchecker --fresh as well for independent kernel replay.
-/
import FirstFoot
import ProofAudit

set_option maxHeartbeats 0 in
run_cmd auditProject [`FirstFoot]
