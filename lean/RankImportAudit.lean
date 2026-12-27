/-
Check all five project libraries together. Run lake build SmallRanks
ProofAudit followed by lake env lean RankImportAudit.lean.
-/
import SmallRanks
import ProofAudit

set_option maxHeartbeats 0 in
run_cmd auditProject [`FirstFoot, `MatrixHeat, `MetricHeat, `CommonRay, `SmallRanks]
