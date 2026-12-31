/-
Distance to the nearest hyperplane in a full affine family is comparable to the absolute sine of its phase.
-/
import PolarHeat.PositiveTrace
import PolarHeat.SmoothPolarOperator

open Filter Metric Finset Real MeasureTheory Module
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Chamber
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y v : V} {t u : ℝ} {w : Mirror V} {W : Finset (Mirror V)}

variable {A : V → V} {S : Set V}

open Harmonic Stratum
variable {f : V → ℝ} {κ : Type} [Fintype κ] {R : κ → Factor V} {n : κ → ℕ}
    {L : Submodule ℤ V} {r : Factor V}

lemma sine_round (t : ℝ) : 2*|t-(round t:ℝ)| ≤ |sin (π*t)| := by
  let u := π*t-(round t:ℝ)*π
  have hh : |u| = π*|t-(round t:ℝ)| := by
    rw [show u = π*(t-(round t:ℝ)) by unfold u;ring,abs_mul,abs_of_pos pi_pos]
  have he : |sin u| = |sin (π*t)| := by
    rw [show u = π*t - (round t:ℝ)*π from rfl,sin_sub_int_mul_pi,abs_mul]
    simp
  have hl := mul_le_sin (abs_nonneg u) (show |u| ≤ π/2 by
    rw [hh,div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (abs_sub_round t) pi_pos.le)
  rw [← he,← div_mul_cancel₀ 2 pi_ne_zero,mul_assoc,← hh]
  refine hl.trans ?_
  rcases le_total 0 u with h|h
  · rw [abs_of_nonneg h];exact le_abs_self _
  rw [abs_of_nonpos h,sin_neg]
  exact neg_le_abs _

def separation (r : Factor V) (x : V) := infDist x {y | r.Singular y}

lemma sine_lower (hr : r.a ≠ 0) (x : V) :
    2*‖r.a‖ * separation r x ≤ |sin (r.phase x)| := by
  let t := ⟪r.a,x⟫
  let y := x-((t-(round t:ℝ))/‖r.a‖^2) • r.a
  have hp := norm_pos_iff.mpr hr
  have hy : r.Singular y := by
    have he : ⟪r.a,y⟫ = (round t:ℝ) := by
      unfold y
      rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ (by positivity)]
      exact sub_sub_cancel _ _
    rw [Factor.Singular,Factor.phase,he,mul_comm,sin_int_mul_pi]
  apply le_trans _ (sine_round t)
  refine (mul_le_mul_of_nonneg_left (infDist_le_dist_of_mem
    (show y ∈ {y | r.Singular y} from hy)) (by positivity)).trans_eq ?_
  rw [dist_eq_norm,show x-y = _ from sub_sub_cancel _ _,norm_smul,Real.norm_eq_abs,
    abs_div,abs_of_nonneg (sq_nonneg ‖r.a‖)]
  field_simp

end
end PolarHeat.Chamber
