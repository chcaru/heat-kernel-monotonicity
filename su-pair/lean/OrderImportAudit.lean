/-
Check all eight project libraries together. Run lake build JointRays
ProofAudit followed by lake env lean OrderImportAudit.lean.
-/
import JointRays
import ProofAudit

set_option maxHeartbeats 0 in
run_cmd auditProject [`FirstFoot, `MatrixHeat, `MetricHeat, `CommonRay, `SmallRanks, `AnalyticMix,
  `FootCurvature, `JointRays]
