/-
Realization of a finite space of continuous functions with its volume inner product.
-/
import PolarHeat.InvariantSpaces
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.L2Space

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Modes
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {W W' : Submodule ℝ C(X,ℝ)} {f g : C(X,ℝ)}

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

structure System (μ : Measure X) (W : Submodule ℝ C(X,ℝ))
    (j : H →ₗ[ℝ] C(X,ℝ)) : Prop where
  image : j.range = W
  dot : ∀ u v, ⟪u,v⟫ = ∫ x, j u x * j v x ∂μ

omit [μ.IsOpenPosMeasure] in
theorem l2_pair (μ : Measure X) [IsFiniteMeasure μ] (f g : C(X,ℝ)) :
    ⟪ContinuousMap.toLp 2 μ ℝ f,ContinuousMap.toLp 2 μ ℝ g⟫ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ f,ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ g] with x hx hy
  rw [hx,hy,Real.inner_apply,mul_comm]

variable (μ)

theorem system_exists (h : W.FG) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : FiniteDimensional ℝ H) (j : H →ₗ[ℝ] C(X,ℝ)), System μ W j := by
  let i := (ContinuousMap.toLp 2 μ ℝ : C(X,ℝ) →L[ℝ] Lp ℝ 2 μ).toLinearMap.comp W.subtype
  have hi : Function.Injective i := (ContinuousMap.toLp_injective μ).comp Subtype.val_injective
  let e := LinearEquiv.ofInjective i hi
  let j := W.subtype.comp e.symm.toLinearMap
  haveI := (Submodule.fg_iff_finiteDimensional W).mp h
  refine ⟨i.range,inferInstance,inferInstance,inferInstance,j,?_,?_⟩
  · rw [show j = W.subtype.comp e.symm.toLinearMap from rfl,
      LinearMap.range_comp,LinearEquiv.range,Submodule.map_top,Submodule.range_subtype]
  · intro u v
    rw [← l2_pair μ]
    have he (z : i.range) : ContinuousMap.toLp 2 μ ℝ (j z) = z :=
      congrArg Subtype.val (e.apply_symm_apply z)
    rw [he,he]
    rfl

end
end PolarHeat.Riemann.Modes
