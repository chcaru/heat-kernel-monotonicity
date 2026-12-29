/-
The primitive of a continuous path as a bounded linear map, including both endpoint derivatives.
-/
import PolarHeat.PathOperator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.ODE.ExistUnique

open Filter Metric
open scoped ContDiff Topology

namespace PolarHeat.Geometry
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

open MeasureTheory
open scoped unitInterval

variable [CompleteSpace E]


def clamp (t : ℝ) : I := Set.projIcc 0 1 zero_le_one t

lemma clamp_cont : Continuous clamp := continuous_projIcc (h := zero_le_one)

@[simp] lemma clamp_val (t : I) : clamp t = t := Set.projIcc_of_mem _ t.property

omit [CompleteSpace E] [NormedSpace ℝ E] in
lemma extended (u : C(I,E)) : Continuous (u ∘ clamp) := u.continuous.comp clamp_cont

def primitive (u : C(I,E)) (t : ℝ) := ∫ s in (0 : ℝ)..t, u (clamp s)

lemma primitive_deriv (u : C(I,E)) (t : ℝ) :
    HasDerivAt (primitive u) (u (clamp t)) t :=
  intervalIntegral.integral_hasDerivAt_right ((extended u).intervalIntegrable 0 t)
    ((extended u).stronglyMeasurableAtFilter _ _) (extended u).continuousAt

def integralLinear : C(I,E) →ₗ[ℝ] C(I,E) where
  toFun u := ⟨fun t => primitive u t,
    (continuous_iff_continuousAt.mpr fun t => (primitive_deriv u t).continuousAt).comp
      continuous_subtype_val⟩
  map_add' := by
    intro u v
    ext t
    exact intervalIntegral.integral_add ((extended u).intervalIntegrable 0 (t:ℝ))
      ((extended v).intervalIntegrable 0 t)
  map_smul' := by
    intro c u
    ext t
    exact intervalIntegral.integral_smul c (u ∘ clamp) (a := 0) (b := t) (μ := volume)

def integrate : C(I,E) →L[ℝ] C(I,E) := by
  refine (integralLinear (E := E)).mkContinuous 1 ?_
  intro u
  rw [one_mul,ContinuousMap.norm_le _ (norm_nonneg u)]
  intro t
  change ‖primitive u t‖ ≤ _
  exact (intervalIntegral.norm_integral_le_of_norm_le_const (f := (u ∘ clamp))
    (a := 0) (b := (t:ℝ)) (fun s _ => u.norm_coe_le_norm (clamp s))).trans
    (mul_le_of_le_one_right (norm_nonneg u) (by rw [sub_zero,abs_of_nonneg t.2.1];exact t.2.2))

lemma integrate_apply (u : C(I,E)) (t : I) : integrate u t = primitive u t := rfl

@[simp] lemma integrate_zero (u : C(I,E)) : integrate u 0 = 0 := by
  rw [integrate_apply,primitive,show (↑(0:I) : ℝ) = 0 by rfl,intervalIntegral.integral_same]

lemma integrate_deriv (u : C(I,E)) (t : I) :
    HasDerivWithinAt (integrate u ∘ clamp) (u t) I (t:ℝ) := by
  have h := (primitive_deriv u t).hasDerivWithinAt (s := (I : Set ℝ))
  rw [clamp_val] at h
  apply h.congr
  · intro y hy
    rw [Function.comp_apply,show clamp y = ⟨y,hy⟩ from Set.projIcc_of_mem _ hy]
    rfl
  · rw [Function.comp_apply,clamp_val];rfl


lemma integrate_clm [CompleteSpace F] (A : E →L[ℝ] F) (u : C(I,E)) (t : I) :
    integrate (A.compLeftContinuous ℝ I u) t = A (integrate u t) :=
  A.intervalIntegral_comp_comm ((extended u).intervalIntegrable 0 (t:ℝ))

lemma integrate_const (u : E) (t : I) :
    integrate (ContinuousMap.const I u) t = (t:ℝ) • u := by
  rw [integrate_apply,primitive]
  simp

end
end PolarHeat.Geometry
