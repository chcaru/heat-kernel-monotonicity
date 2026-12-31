/-
The ordinary Riemannian volume is unique and its normalization has an explicit inverse.
-/
import PolarHeat.VolumeNormalization
import PolarHeat.VolumeUnique

open Bundle Manifold MeasureTheory Filter Set
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [MeasurableSpace X] {α μ : Measure X} {u : ℝ → X → ℝ} {o : X}

variable [BorelSpace X] [CompactSpace X]

open Volume

theorem Volume.Raw.unique {β : Measure X} (a : Raw E α) (b : Raw E β) : α = β := by
  obtain ⟨f,hf⟩ := cover E (X:=X)
  refine Measure.ext (fun U hu => local_to_global α β
    (fun x => (chartAt E x).open_source.measurableSet) f hf hu ?_)
  intro x s hm hs _
  rw [a _ _ hm hs,b _ _ hm hs]

variable [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

theorem Volume.Raw.mass [Nonempty X] (a : Raw E α) : 0 < α.real univ := by
  haveI := a.locally_finite
  exact ENNReal.toReal_pos (a.positive _ isOpen_univ univ_nonempty).ne' (measure_ne_top α univ)

theorem Volume.Raw.normalize (a : Raw E α) (m : ProbabilityVolume E μ) :
    μ = (α univ)⁻¹ • α ∧ α = α univ • μ := by
  haveI := m.1
  haveI := nonempty_of_isProbabilityMeasure μ
  haveI := a.locally_finite
  have h := m.unique a.probability
  refine ⟨h,?_⟩
  rw [h,smul_smul,ENNReal.mul_inv_cancel (a.positive _ isOpen_univ univ_nonempty).ne'
    (measure_ne_top α univ),one_smul]

end
end PolarHeat.Riemann
