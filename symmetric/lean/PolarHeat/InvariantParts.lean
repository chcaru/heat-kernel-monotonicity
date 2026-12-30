/-
Spectral projections commute with isometries and isolate a classical eigenspace by volume pairings.
-/
import PolarHeat.ClosedParts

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

variable (i : Rate E X)
omit [μ.IsOpenPosMeasure] in
theorem part_fixed (e : X ≃ᵢ X) (hi : ∀ y, f (e y) = f y) (x : X) :
    D.part i f (e x) = D.part i f x := by
  rw [D.part_eq,D.part_eq,← (D.law.invariant e).integral_comp
    e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun y => D.kernel i (e x) y * f y)]
  simp only [D.fixed,hi]

omit [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [μ.IsOpenPosMeasure] in
theorem part_zero (he : (∫ x, D.part i f x * f x ∂μ) = 0) : D.part i f = 0 := by
  have hz : D.project i f = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ),D.pairing]
    exact he
  rw [part,hz,map_zero]

include D in
omit [BorelSpace X] [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] in
theorem space_closed (r : ℝ) : IsClosed (space E X r : Set C(X,ℝ)) := by
  by_cases h : space E X r = ⊥
  · rw [h,Submodule.bot_coe]
    exact isClosed_singleton
  let i : Rate E X := ⟨r,h⟩
  haveI := (Submodule.fg_iff_finiteDimensional _).mp (D.count.level i).finite
  exact (space E X i.1).closed_of_finiteDimensional

theorem isolated [Nonempty X] (h : ∀ i : Rate E X, i.1 ≠ r →
    (∫ x, D.part i f x * f x ∂μ) = 0) : f ∈ space E X r := by
  apply D.closed_parts f (D.space_closed r)
  intro i
  by_cases he : i.1 = r
  · subst r
    exact D.system i _
  rw [D.part_zero i (h i he)]
  exact Submodule.zero_mem _

end Decomposition

end
end PolarHeat.Riemann.Modes
