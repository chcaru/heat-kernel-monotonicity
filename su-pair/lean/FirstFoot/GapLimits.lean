/-
An exact terminal criterion for every reflection axis.
-/
import FirstFoot.GapSymmetry

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Trajectory

open ArcRank
variable {n : ℕ} (m : Trajectory n) {A : ℤ → ℝ} {a : ℤ} {T : ℝ}
    (hu : ∀ i, Tendsto (fun t => m.X t i/t) atTop (𝓝 (A i)))
include hu

theorem center_limits (a i : ℤ) :
    Tendsto (fun t => pairCenter (m.X t) a i/t) atTop (𝓝 (pairCenter A a i)) := by
  simp_rw [pairCenter,div_right_comm _ (2:ℝ),add_div]
  exact ((hu i).div_const 2).add ((hu (a-i)).div_const 2)

theorem fold_iff : (∀ t, 0 < t → Folded n (m.X t) a) ↔ test n A a := by
  rw [test_iff]
  constructor
  · intro h i hi j hj hij
    apply le_of_tendsto_of_tendsto (m.center_limits hu a j) (m.center_limits hu a i)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact div_le_div_of_nonneg_right (h t ht hi hj hij) ht.le
  exact fun h _ ht => m.reflect _ (fun k _ => m.center_limits hu a k) h ht

theorem symmetry_iff_all (hn : 0 < n) :
    ArcRank.symmetry A a ↔ ∀ t, 0 < t → ArcRank.symmetry (m.X t) a := by
  constructor
  · intro h t ht
    have he := symmetry_iff.mp h
    have hc := m.equal_profile hn (fun k _ => m.center_limits hu a k)
      (fun i _ j _ _ => (he j i).le) (he _ _) ht
    exact symmetry_iff.mpr fun i j => (hc i).trans (hc j).symm
  intro h
  refine symmetry_iff.mpr fun i j => ?_
  apply tendsto_nhds_unique (m.center_limits hu a i)
  refine (m.center_limits hu a j).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [symmetry_iff.mp (h _ ht) j i]

end Trajectory

end
end HeatKernel.FirstFoot
