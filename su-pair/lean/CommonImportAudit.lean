/-
Check all four project libraries together. Run lake build CommonRay
ProofAudit followed by lake env lean CommonImportAudit.lean.
-/
import CommonRay
import ProofAudit

set_option maxHeartbeats 0 in
run_cmd auditProject [`FirstFoot, `MatrixHeat, `MetricHeat, `CommonRay]
