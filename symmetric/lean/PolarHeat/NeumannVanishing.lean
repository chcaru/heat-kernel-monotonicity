/-
At every compact set, a smooth function with Neumann conditions has a linearly vanishing derivative, even at intersections.
-/
import PolarHeat.WallSeparation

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

def quotient (r : Factor V) (f : V → ℝ) :=
  filled r.a (D r.a f) (fun y => sin (r.phase y))

lemma quotient_smooth (hr : r.a ≠ 0) (hf : ContDiff ℝ ∞ f)
    (hb : ∀ x, r.Singular x → D r.a f x = 0) : ContDiff ℝ ∞ (quotient r f) := by
  have hp : ContDiff ℝ ∞ r.phase := contDiff_const.mul (innerSL ℝ r.a).contDiff
  exact filled_smooth (smoothD hf _) hp.sin (fun _ => hb _) (fun _ => simple_sine hr)
    (fun _ => sine_projection hr)

lemma quotient_eq (hb : ∀ x, r.Singular x → D r.a f x = 0) (x : V) :
    D r.a f x = sin (r.phase x) * quotient r f x := by
  by_cases hx : sin (r.phase x) = 0
  · rw [hb x hx,hx,zero_mul]
  rw [quotient,filled,if_neg hx,mul_div_cancel₀ _ hx]

lemma normal_linear (hr : r.a ≠ 0) (hf : ContDiff ℝ ∞ f)
    (hb : ∀ x, r.Singular x → D r.a f x = 0) (hc : IsCompact S) :
    ∃ C > 0, ∀ x ∈ S, |D r.a f x| ≤ C * separation r x := by
  obtain ⟨M,h⟩ := hc.exists_bound_of_continuousOn
    (quotient_smooth hr hf hb).continuous.continuousOn
  have hp := norm_pos_iff.mpr hr
  refine ⟨π*‖r.a‖*(|M|+1),by positivity,fun x hx => ?_⟩
  rw [quotient_eq hb,abs_mul,mul_right_comm (π*‖r.a‖)]
  exact mul_le_mul (sine_upper hr _) ((show |quotient r f x| ≤ M by simpa using h x hx).trans
    (by linarith [le_abs_self M])) (abs_nonneg _)
      (mul_nonneg (by positivity) infDist_nonneg)

end
end PolarHeat.Chamber
