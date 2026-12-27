/-
Strict reflection for every nonconstant ordered terminal profile.
-/
import FirstFoot.StrictRank

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Trajectory

variable {n : ℕ} (m : Trajectory n) {a : ℤ} {T : ℝ}
  {U : ℤ → ℝ} (hn : 0 < n)
  (hu : ∀ i ∈ representatives n a,
    Tendsto (fun t => pairCenter (m.X t) a i / t) atTop (𝓝 (U i)))
  (ho : AntitoneOn U ↑(representatives n a))

include hn hu ho

theorem strict_profile (hl : U ((a+n)/2) < U ((a+1)/2)) (ht : 0 < T) :
    StrictAntiOn (pairCenter (m.X T) a) ↑(representatives n a) := by
  have hr (t : ℝ) (h : 0 < t) := m.reflect U hu ho h
  have hs : 0 < centerSpan (m.X T) a ((a+1)/2) ((a+n)/2) := by
    apply m.strict_centers hn ht (fun t h => (hr t h).range (m.row t h) hn rfl rfl)
    have h₀ := hu ((a+1)/2) (mem_reps.mpr (by omega))
    have h₁ := hu ((a+n)/2) (mem_reps.mpr (by omega))
    obtain ⟨t,ht',h⟩ := ((eventually_ge_atTop T).and
      ((h₀.sub h₁).eventually (eventually_gt_nhds (sub_pos.mpr hl)))).exists
    refine ⟨t,ht',?_⟩
    rw [← sub_div,lt_div_iff₀ (ht.trans_le ht'),zero_mul] at h
    exact h
  intro i hi j hj hij
  refine lt_of_le_of_ne (hr T ht hi hj hij.le) ?_
  intro he
  have hc := m.constant_of_tie hr ht hi hj hij he.symm
  rw [centerSpan,hc ((a+1)/2),hc ((a+n)/2),sub_self] at hs
  exact hs.false

end Trajectory

end
end HeatKernel.FirstFoot
