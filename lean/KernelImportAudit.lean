/-
Audit the axiom dependencies of MatrixHeat and its project imports.
Run lake build MatrixHeat ProofAudit followed by lake env lean KernelImportAudit.lean.
Use leanchecker --fresh as well for independent kernel replay.
-/
import MatrixHeat
import ProofAudit

set_option maxHeartbeats 0 in
run_cmd auditProject [`FirstFoot, `MatrixHeat]
