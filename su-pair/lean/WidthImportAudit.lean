/-
Check all seven project libraries together. Run lake build FootCurvature
ProofAudit followed by lake env lean WidthImportAudit.lean.
-/
import FootCurvature
import ProofAudit

set_option maxHeartbeats 0 in
run_cmd auditProject [`FirstFoot, `MatrixHeat, `MetricHeat, `CommonRay, `SmallRanks, `AnalyticMix,
  `FootCurvature]
