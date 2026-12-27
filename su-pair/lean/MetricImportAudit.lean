/-
Check the Riemannian proof and its two project dependencies together.
Run lake build MetricHeat ProofAudit followed by lake env lean MetricImportAudit.lean.
-/
import MetricHeat
import ProofAudit

set_option maxHeartbeats 0 in
run_cmd auditProject [`FirstFoot, `MatrixHeat, `MetricHeat]
