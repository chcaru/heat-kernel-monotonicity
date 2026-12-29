/-
The three exact integration identities for the cutoff field follow from translations and dilations.
-/
import PolarHeat.ConeChanges
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Face
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {X : Type} [TopologicalSpace X]

open PDE
open scoped ContDiff

variable {ι : Type} [Fintype ι] {S : ι → Factor V} {f g : V → ℝ} {v y d : V} {u c : ℝ}

open MeasureTheory

variable [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    {μ : Measure V} [μ.IsAddHaarMeasure] {P : Patch V X} {W : V → ℝ} {ρ : ℝ}


namespace ConeMeasure
variable [CompactSpace X] (h : ConeMeasure P μ W ρ) (hf : ContDiff ℝ ∞ f) (hs : Supported ρ f)
omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
lemma small_shift (v : V) (hρ : 0 < ρ) : ∀ᶠ a : ℝ in 𝓝 0, ‖a • v‖ ≤ ρ :=
  ((show Continuous (fun a : ℝ => ‖a • v‖) by fun_prop).continuousAt.eventually
    (gt_mem_nhds (by simpa using hρ))).mono fun _ e => e.le

include h hf hs

omit [FiniteDimensional ℝ V] in
lemma flat {G : C(X,ℝ)} (hg : ∀ x, G x = D P.d f (P.y x)) :
    P.E.val G = 0 := by
  apply (displace_deriv P.E hf P.y (ContinuousMap.const X P.d) hg).unique
  refine (hasDerivAt_const _ (∫ y,W y * f y ∂μ)).congr_of_eventuallyEq ?_
  filter_upwards [small_shift P.d h.radius] with a ha
  simp only [h.translations hf hs ha,h.invariant]

lemma one_sided {G : C(X,ℝ)} (hg : ∀ x, G x = D P.q f (P.y x))
    (hp : ∀ y, 0 ≤ f y) : 0 ≤ P.E.val G := by
  apply ge_of_tendsto (displace_deriv P.E hf P.y (ContinuousMap.const X P.q) hg).tendsto_slope_zero_right
  filter_upwards [nhdsWithin_le_nhds (small_shift P.q h.radius),self_mem_nhdsWithin]
    with a ha ha'
  have ha0 : 0 < a := ha'
  rw [zero_add,smul_eq_mul,h.translations hf hs ha,h.translations hf hs
    (show ‖(0:ℝ) • P.q‖ ≤ ρ by simpa using h.radius.le)]
  simp only [zero_smul,sub_zero]
  refine mul_nonneg (by positivity) (sub_nonneg.mpr (integral_mono
    (hs.integrable hf.continuous h.continuous)
    (hs.integrable hf.continuous (h.continuous.comp (continuous_id.sub continuous_const))) ?_))
  intro x
  exact mul_le_mul_of_nonneg_right (h.monotone _ ha0.le x) (hp x)

lemma radial {G : C(X,ℝ)} (hg : ∀ x, G x = D (P.y x) f (P.y x)) :
    P.E.val G = -P.dim * P.E.val (P.restrictTo f hf.continuous) := by
  apply (displace_deriv P.E hf P.y P.y hg).unique
  have h₁ := ((((hasDerivAt_id' (0:ℝ)).const_add 1).rpow_const (p := -P.dim)
    (Or.inl (by simp))).mul_const (P.E.val (P.restrictTo f hf.continuous)))
  simp only [add_zero,one_mul,one_rpow,mul_one] at h₁
  apply h₁.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (show -(1/2:ℝ) < 0 by norm_num)] with a ha using
    h.dilation hf hs (by linarith)

end ConeMeasure
end
end PolarHeat.Face
