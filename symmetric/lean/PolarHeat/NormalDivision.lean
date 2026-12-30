/-
Smooth division of an odd normal derivative across a reflection wall, with a parameter.
-/
import PolarHeat.MomentDivision
import PolarHeat.PullSource
import PolarHeat.PolarEquation

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Geometry Module MeasureTheory
open scoped ContDiff
variable {a v : V} {s u : ℝ} {f : V → ℝ} {F H : ℝ × V → ℝ}

def bounce (a : V) := (Mirror.mk a 0).linear

lemma bounce_apply (a x : V) : bounce a x = x - (2*⟪a,x⟫ / ‖a‖^2) • a :=
  Mirror.linear_eq ..

lemma bounce_neg (a : V) : bounce (-a) = bounce a := by
  ext x
  simp [bounce_apply,neg_div,sub_eq_add_neg]

lemma bounce_self (a : V) : bounce a a = -a := by
  by_cases h : a = 0
  · simp [h]
  rw [bounce_apply,real_inner_self_eq_norm_sq,
    mul_div_cancel_right₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr h)),two_smul]
  abel

lemma bounce_move (A : V ≃ₗᵢ[ℝ] V) (a x : V) :
    A (bounce a x) = bounce (A a) (A x) := by
  rw [bounce_apply,bounce_apply,map_sub,map_smul,A.norm_map,A.inner_map_map]

def normalQuot (F : ℝ × V → ℝ) (a : V) (p : ℝ × V) :=
  chord 0 (D (spatial a) (D (spatial a) F)) (p.1,bounce a p.2) p / ‖a‖^2

theorem normal_smooth (h : ContDiff ℝ ∞ F) (a : V) :
    ContDiff ℝ ∞ (normalQuot F a) :=
  ((chord_smooth (smoothD (smoothD h (spatial a)) (spatial a)) 0).comp
    ((contDiff_fst.prodMk ((bounce a).contDiff.comp contDiff_snd)).prodMk contDiff_id)).div_const _

lemma normal_product (h : ContDiff ℝ ∞ F) (he : ∀ x, F (s,bounce a x) = F (s,x)) (y : V) :
    ⟪a,y⟫ * normalQuot F a (s,y) = fderiv ℝ (slice F s) y a := by
  have hh := pull_gradient (bounce a) ((slice_smooth h s).differentiable (by simp)) y a
  rw [show slice F s ∘ bounce a = slice F s from funext he,bounce_self,map_neg] at hh
  let c := (2*⟪a,y⟫ / ‖a‖^2)
  have hp : (s,y) - (s,bounce a y) = c • spatial a := by
    simp [bounce_apply,spatial,c]
  have hk := chord_gradient (smoothD h (spatial a)) hp
  rw [slice_grad h,slice_grad h,hh,← neg_add_eq_sub] at hk
  rw [hh]
  unfold normalQuot
  dsimp only [c] at hk
  linear_combination hk / 2
end
end PolarHeat.Stratum
