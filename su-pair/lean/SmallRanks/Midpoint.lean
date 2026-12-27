/-
The midpoint is unique below distance pi. In the eigenbasis of the
endpoint the two halves have the same diagonal matrix.
-/
import SmallRanks.Columns

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.SmallRanks
noncomputable section

open Turns Weyl MatrixHeat

open Wronskians MetricHeat
variable {n : ℕ} {u : Vec n} {d : ℕ} {B : Fin d → Mat n} {A : Mat n}

theorem angle_squared (u : Vec n) : (∑ i, (2*π*u i)^2) = cost (generator u) := by
  rw [square_cost]
  simp only [mul_pow,← mul_sum]

theorem saturated (hA : A ∈ Matrix.specialUnitaryGroup (Fin n) ℂ)
    (hθ : ∀ i, |2*π*u i| < π)
    (hh : 2*(columnSum A + columnSum (star A * point u)) ≤ cost (generator u)) :
    A = point ((1/2:ℝ) • u) := by
  apply column_diagonal hA
  intro i
  have he : (2*π*u i)^2 = 2*(angle (A i i)^2 + angle ((star A * point u) i i)^2) := by
    refine (column_energy hA hθ i).eq_of_not_lt fun hi => ?_
    have ht := sum_lt_sum (fun j _ => column_energy hA hθ j) ⟨i,mem_univ _,hi⟩
    rw [angle_squared,← mul_sum,sum_add_distrib] at ht
    exact hh.not_gt ht
  rw [point,Matrix.mul_diagonal,Matrix.star_apply,Complex.star_def,Function.comp_apply,phase_angle] at he
  rw [Pi.smul_apply,smul_eq_mul,phase_angle,
    show 2*π*(1/2*u i) = 2*π*u i/2 by ring]
  exact equal_phase (column_le hA i) (hθ i) he

structure Halfway (h : Axes B) (a b z : SU n) : Prop where
  near : h.space.dist a b < π
  left : h.space.dist a z = h.space.dist a b / 2
  right : h.space.dist z b = h.space.dist a b / 2

variable {h : Axes B} {a b z : SU n}

theorem Halfway.diagonal (m : Halfway h a b z) (hn : 0 < n) (U : unitary (Mat n))
    (he : view U (a⁻¹*b) = point u) (hc : h.space.dist a b ^2 = cost (generator u)) :
    view U (a⁻¹*z) = point ((1/2:ℝ) • u) := by
  letI := h.space.toPseudoMetricSpace
  apply saturated (view_group U _)
  · intro i
    have hl : (2*π*u i)^2 ≤ cost (generator u) :=
      (single_le_sum (f := fun j => (2*π*u j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans_eq
        (angle_squared _)
    rw [← hc] at hl
    exact (abs_le_of_sq_le_sq hl dist_nonneg).trans_lt m.near
  have ha := column_bound hn h a z U
  have hb := column_bound hn h z b U
  have hv : view U (z⁻¹*b) = star (view U (a⁻¹*z)) * point u := by
    rw [← view_inv,← he,← view_mul,mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left]
  rw [m.left] at ha
  rw [hv,m.right] at hb
  linarith

theorem Halfway.unique (m : Halfway h a b z) (hn : 0 < n) {w : SU n} (mw : Halfway h a b w) :
    z = w := by
  obtain ⟨u,⟨_,U,he⟩,_,hc,_⟩ := CommonRay.intrinsic hn h a b
  have hv := (view_eq U _).mpr he
  exact mul_left_cancel (view_injective U
    ((m.diagonal hn U hv hc).trans (mw.diagonal hn U hv hc).symm))

theorem Halfway.reflect (m : Halfway h a b z) (hn : 0 < n) :
    a⁻¹*b = a⁻¹*z * (a⁻¹*z) := by
  obtain ⟨u,⟨_,U,he⟩,_,hc,_⟩ := CommonRay.intrinsic hn h a b
  have hv := (view_eq U _).mpr he
  apply view_injective U
  rw [hv,view_mul,m.diagonal hn U hv hc,← point_add,← add_smul,
    show (1/2:ℝ)+1/2=1 by norm_num,one_smul]

end
end HeatKernel.FirstFoot.SmallRanks
