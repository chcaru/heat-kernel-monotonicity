/-
Change variables in the local weighted integral before differentiating. No integration by parts across a seam is needed.
-/
import PolarHeat.ConeMeasure
import Mathlib.MeasureTheory.Group.Integral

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
variable (h : ConeMeasure P μ W ρ) (hf : ContDiff ℝ ∞ f) (hs : Supported ρ f)
include h hf hs

omit [FiniteDimensional ℝ V] in
lemma translations {u : V} {a : ℝ} (ha : ‖a • u‖ ≤ ρ) :
    P.E.val (displaced f hf.continuous P.y (ContinuousMap.const X u) a) =
    ∫ z, W (z-a • u) * f z ∂μ := by
  have he := h.integral _ (hf.continuous.comp (continuous_id.add continuous_const))
    (hs.translate ha)
  rw [← integral_add_right_eq_self (fun z => W (z-a • u) * f z) (a • u)]
  simpa only [add_sub_cancel_right] using! he

lemma dilation {a : ℝ} (ha : 1/2 ≤ 1+a) :
    P.E.val (displaced f hf.continuous P.y P.y a) =
      (1+a) ^ (-P.dim) * P.E.val (P.restrictTo f hf.continuous) := by
  have hv : 0 < 1+a := by linarith
  have hx : Supported (2*ρ) f := fun y hy => hs y (by linarith [h.radius])
  have ht := h.integral (fun x => f ((1+a) • x)) (by have := hf.continuous; fun_prop)
    (hs.scale ha)
  have he : displaced f hf.continuous P.y P.y a =
      P.restrictTo (fun x => f ((1+a) • x))
        (by have := hf.continuous; fun_prop) := by
    ext x
    simp only [displaced,Patch.restrictTo,ContinuousMap.coe_mk,add_smul,one_smul]
  rw [he,ht,h.integral _ _ hx]
  have h₁ := μ.integral_comp_smul (fun z => W z * f z) (1+a)
  simp only [h.scale _ hv,mul_assoc,integral_const_mul,
    abs_of_pos (inv_pos.mpr (pow_pos hv _)),smul_eq_mul] at h₁
  apply mul_left_cancel₀ (Real.rpow_pos_of_pos hv (P.dim - (Module.finrank ℝ V:ℝ))).ne'
  rw [h₁,← mul_assoc,← Real.rpow_add hv,show P.dim - (Module.finrank ℝ V:ℝ) + -P.dim = -(Module.finrank ℝ V:ℝ) by ring,
    Real.rpow_neg hv.le,
    Real.rpow_natCast]

end ConeMeasure
end
end PolarHeat.Face
