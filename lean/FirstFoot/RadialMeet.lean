/-
The first nonzero splitting order restores the confluent determinant.
-/
import FirstFoot.RadialRows

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Radial

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {d r : ℕ}

theorem repeated (w : Orders (d+1)) (σ : ℕ) (t x : ℝ) (hr : r < d) :
    sample w (join (pureColumn σ 0 t x r) (core d σ t x)) = 0 := by
  let j : Fin d := ⟨d-1-r,by omega⟩
  have he : consecutive d j = r := by unfold consecutive j; simp; omega
  rw [join_det]
  let B := fun j => core d σ t x j ∘ w
  have hh : pureColumn σ 0 t x r ∘ w = B j := by unfold B core; rw [he]
  rw [hh]
  exact functional_zero _ _

theorem meet_zero (d σ : ℕ) (t x z : ℝ) (hr : r < d) (k : ℕ) :
    pairDet d σ t x 0 z r k = 0 := by
  rw [pairDet,pairRows,split]
  apply sum_eq_zero
  intro i _
  rw [repeated _ σ t x hr,mul_zero]

theorem extra (m σ : ℕ) (t x z : ℝ) (k : ℕ) :
    sample (consecutive (m+1)) (join (pureColumn σ z t x k) (core m σ t x)) =
      Mixed.stripped m σ z t x k := by
  rw [split,Mixed.stripped,det,Matrix.det_succ_row_zero]
  refine sum_congr rfl fun j _ => ?_
  rw [core_matches,Matrix.of_apply,first]
  rfl

theorem meet (d σ : ℕ) (t x z : ℝ) (k : ℕ) :
    pairDet d σ t x 0 z d k = Mixed.stripped (d+1) σ z t x k := by
  rw [pairDet,pairRows,← core_more,extra]

end Radial

end
end HeatKernel.FirstFoot
