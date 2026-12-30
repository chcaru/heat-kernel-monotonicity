/-
Constant diagonal, dimension, and squared differences of evaluations.
-/
import PolarHeat.IntrinsicResolution
import PolarHeat.AllClassicalModes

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
variable (D : Decomposition E μ) (i : Rate E X)
open Module InnerProductSpace

omit [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] in
theorem dimension : D.size i = (finrank ℝ (space E X i.1) : ℝ) := by
  rw [← (D.p i).image,LinearMap.finrank_range_of_inj (D.p i).injective]
  rfl

omit [μ.IsOpenPosMeasure]
theorem eval_norm (x : X) : ‖D.evaluation i x‖^2 = D.size i := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _).symm.trans
    ((D.gram i x x).trans (by rw [D.self]))

theorem gap (x y : X) : D.kernel i x x - D.kernel i x y =
    (1/2 : ℝ) * ‖D.evaluation i x - D.evaluation i y‖^2 := by
  rw [norm_sub_sq (𝕜 := ℂ),D.gram,D.eval_norm,D.eval_norm,D.self]
  simp only [RCLike.re_to_complex,Complex.ofReal_re]
  ring

end Decomposition

end
end PolarHeat.Riemann.Modes
