/-
The eigenvalue bound follows from the maximum principle on a continuous representative.
-/
import PolarHeat.StrongEvolution

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

variable [CompactSpace X] {K : ℝ → X → X → ℝ} {t u : ℝ} {x y : X}

namespace HeatKernel
variable (k : HeatKernel E μ K)

open Representation
variable [IsProbabilityMeasure μ] {s : ℝ}
    (bal : ∀ t, 0 < t → ∀ x y, K t x y = K t y x)

theorem response_bound (ht : 0 < t) (f : C(X,ℝ)) :
    ‖k.response t (ContinuousMap.toLp 2 μ ℝ f)‖ ≤ ‖f‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro x
  have h : Walk.Row μ (K t x) := ⟨k.row ht x,k.nonneg ht x,k.unit ht x⟩
  rw [k.evolved ht,action,if_neg ht.ne',Real.norm_eq_abs]
  exact h.average f.continuous f.norm_coe_le_norm

include bal

theorem upper (a : ℝ) (v : Lp ℝ 2 μ) (hv : v ≠ 0) (he : k.operator 1 v = a • v) :
    a ≤ 1 := by
  by_contra! ha
  have hp : 0 < a := by linarith
  haveI := k.support
  obtain ⟨f,hf⟩ : ∃ f : C(X,ℝ), k.operator 1 v = ContinuousMap.toLp 2 μ ℝ f :=
    ⟨_,k.integral_formula 1 v⟩
  have hn : f ≠ 0 := fun e => smul_ne_zero hp.ne' hv (he.symm.trans (by rw [hf,e,map_zero]))
  have hl : k.response 1 (ContinuousMap.toLp 2 μ ℝ f) = a • f := by
    apply ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) μ
    rw [← k.operator_apply bal one_pos,map_smul,← hf,he,map_smul,he]
  have hr := k.response_bound one_pos f
  rw [hl,norm_smul,Real.norm_eq_abs,abs_of_pos hp] at hr
  exact (lt_mul_of_one_lt_left (norm_pos_iff.mpr hn) ha).not_ge hr

theorem diffusion : Diffusion k.operator where
  compact := compact_moment μ (k.signal_cont _)
  symm _ _ := symmetric μ (k.signal_cont _)
  add _ ht _ hs := k.operator_add bal ht hs
  strong := k.strong bal
  upper := k.upper bal

end HeatKernel
end
end PolarHeat.Riemann
