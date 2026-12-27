/-
Use three off-pole points. One is fixed. A second isolates the short-time
rate. The third is chosen to handle the rest of the time axis in one step.
-/
import SmallRanks.LocalTest
import SmallRanks.Close
import SmallRanks.Separation

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.SmallRanks
noncomputable section

open Turns Weyl MatrixHeat

open CommonRay MeasureTheory

variable {n : ℕ} {ρ : ℝ → ℝ} {ν : Measure ℝ}

theorem LocalTest.moment (hn : 2 ≤ n) (hi : LocalTest n ν ρ)
    (hp : ∀ᵐ t ∂ν, 0 < t) {b : ℝ} (hb : 0 < b) : Integrable (CommonRay.envelope n b) ν := by
  obtain ⟨x,hx,hix⟩ := hi.somePoint
  obtain ⟨y,_,hiy,a,ha,hs⟩ := hi.choose (early_gap hn hb hx)
  obtain ⟨C,hC,hu⟩ := separate_at_infinity hn ha.1 hx
  obtain ⟨z,_,hiz,hl⟩ := hi.choose hu
  let L := exp (CommonRay.gap n) * C
  have hL : 0 < L := mul_pos (exp_pos _) hC
  have hj := (hiy.change_of_origin hix).norm.fun_add
    ((hiz.change_of_origin hix).norm.const_mul L)
  refine hj.mono' (envelope_measurable _ _).aestronglyMeasurable ?_
  filter_upwards [hp] with t ht
  rw [Real.norm_eq_abs,abs_of_pos (envelope_pos _ _ _)]
  rcases lt_or_ge t a with hat|hat
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg hL.le (norm_nonneg _))
    rw [CommonRay.envelope,if_neg (hat.trans_le ha.2).not_ge,Real.norm_eq_abs]
    exact (hs t ⟨ht,hat⟩).trans (le_abs_self _)
  refine le_add_of_nonneg_of_le (norm_nonneg _) ((envelope_late hn hb ht).trans ?_)
  unfold L
  rw [Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((hl t hat).trans (mul_le_mul_of_nonneg_left
    (le_abs_self _) hC.le)) (exp_pos _).le

theorem LocalTest.admissible (hn : 2 ≤ n) (hi : LocalTest n ν ρ)
    (hne : ν ≠ 0) (hp : ∀ᵐ t ∂ν, 0 < t) : Admissible n ν :=
  ⟨hne,hp,fun _ => hi.moment hn hp⟩

end
end HeatKernel.FirstFoot.SmallRanks
