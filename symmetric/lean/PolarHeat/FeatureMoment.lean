/-
The second moment of a continuous Hilbert-valued function on a compact measured space is a compact operator.
-/
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.OpenPos

open MeasureTheory Filter InnerProductSpace
open scoped RealInnerProductSpace Topology

namespace PolarHeat.Representation
noncomputable section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]

omit [CompleteSpace H] in
lemma compact_one (v : H) : IsCompactOperator (rankOne ℝ v v) := by
  have hc : IsCompactOperator (@id ℝ) :=
    (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℝ)).mpr inferInstance
  exact (hc.comp_clm (innerSL ℝ v)).clm_comp (ContinuousLinearMap.toSpanSingleton ℝ v)

def ideal (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    Submodule ℝ (H →L[ℝ] H) where
  carrier := {T | IsCompactOperator T}
  zero_mem' := isCompactOperator_zero
  add_mem' h k := h.add k
  smul_mem' r _ h := h.smul r

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {μ : Measure X} [IsFiniteMeasure μ] {b : X → H}

def moment (μ : Measure X) (b : X → H) : H →L[ℝ] H := ∫ x, rankOne ℝ (b x) (b x) ∂μ

omit [CompleteSpace H] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] in
lemma continuous_one (hb : Continuous b) :
    Continuous (fun x => rankOne ℝ (b x) (b x)) :=
  ((rankOne ℝ).continuous.comp hb).clm_apply hb

lemma closed_integral {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (V : Submodule ℝ F) (hv : IsClosed (V : Set F)) {u : X → F} (hu : Continuous u)
    (h : ∀ x, u x ∈ V) : (∫ x, u x ∂μ) ∈ V := by
  letI : CompleteSpace V := IsClosed.completeSpace_coe
  let f : X → V := fun x => ⟨u x,h x⟩
  have hf : Continuous f := hu.subtype_mk _
  have hi := hf.integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _)
  have he : (∫ x, u x ∂μ) = V.subtypeL (∫ x, f x ∂μ) := V.subtypeL.integral_comp_comm hi
  rw [he]
  exact (∫ x, f x ∂μ).property

theorem compact_moment (μ : Measure X) [IsFiniteMeasure μ] (hb : Continuous b) :
    IsCompactOperator (moment μ b) := by
  exact closed_integral (μ := μ) (ideal H) isClosed_setOf_isCompactOperator
    (continuous_one hb) (fun x => compact_one (b x))

end
end PolarHeat.Representation
