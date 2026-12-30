/-
Normalize continuous linear functionals by their constant value and their action on the spectral projections.
-/
import PolarHeat.InvariantParts
import PolarHeat.ManifoldMeans

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Modes
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {W W' : Submodule ℝ C(X,ℝ)} {f g : C(X,ℝ)}

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] {r s : ℝ}

attribute [local instance] Decomposition.normed Decomposition.inner Decomposition.fdim

namespace Decomposition
variable (D : Decomposition E μ)
open Module InnerProductSpace

variable {t : ℝ}

theorem mean_test (a : Symmetric E X) (o : X) (T : C(X,ℝ) →L[ℝ] ℝ) (f : C(X,ℝ))
    (ht : ∀ i : Rate E X, i.1 ≠ 0 → T (D.part i f) = 0) :
    T f = T 1 * ∫ x, f x ∂μ := by
  haveI : Nonempty X := ⟨o⟩
  let l := (ContinuousMap.toLp 2 μ ℝ : C(X,ℝ) →L[ℝ] Lp ℝ 2 μ)
  let S := T - T 1 • (innerSL ℝ (l 1)).comp l
  have he (g : C(X,ℝ)) : g ∈ S.ker ↔ T g = T 1 * ∫ x, g x ∂μ := by
    change T g - T 1 * ⟪l 1,l g⟫ = 0 ↔ _
    simp [l,l2_pair,sub_eq_zero]
  apply (he f).mp
  refine D.closed_parts f S.isClosed_ker fun i => (he _).mpr ?_
  have hm : D.part i f ∈ space E X i.1 := D.system i _
  by_cases hi : i.1 = 0
  · have he' : D.part i f = D.part i f o • (1 : C(X,ℝ)) := by
      ext x
      simpa using D.zero_part i a hi hm x o
    rw [he',map_smul]
    simp [mul_comm]
  rw [ht i hi,D.nonzero_mean i hi hm,mul_zero]

end Decomposition

end
end PolarHeat.Riemann.Modes
