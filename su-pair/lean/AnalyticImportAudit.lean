/-
Check all six project libraries together. Run lake build AnalyticMix
ProofAudit followed by lake env lean AnalyticImportAudit.lean.
-/
import AnalyticMix
import ProofAudit

set_option maxHeartbeats 0 in
run_cmd auditProject [`FirstFoot, `MatrixHeat, `MetricHeat, `CommonRay, `SmallRanks, `AnalyticMix]
