/-
Differentiation by the moving isometries preserves rapid decay of mode series.
-/
import PolarHeat.SpatialSummation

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

variable {U : Rate E X → C(X,ℝ)} {u : X → ℝ} {x : X}

/-- Rapid uniform decay measured by the polynomial mode bound. -/
structure Rapid (U : Rate E X → C(X,ℝ)) : Prop where
  mode : ∀ i, U i ∈ space E X i.1
  summable : ∀ m : ℕ, Summable fun i => D.weight i ^ m * ‖U i‖

variable {D}

omit [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [BorelSpace X] [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] in
theorem Rapid.uniform (a : D.Rapid U) : Summable U :=
  Summable.of_norm (by simpa using a.summable 0)

theorem Rapid.differentiate (a : D.Rapid U) (s : Symmetric E X) (R : Reflections E X)
    (x : X) (v : E) :
    ∃ Y, D.Rapid Y ∧ ∀ i y, Y i y = R.slopes x (U i) y v := by
  choose Y hm he using fun i => R.stable_deriv x (D.stable i) (a.mode i) v
  obtain ⟨K,hK,hc⟩ := R.stable_estimate x
  refine ⟨Y,⟨hm,fun m => ?_⟩,he⟩
  have hb (i) : ‖Y i‖ ≤ K * (D.weight i * ‖U i‖) * ‖v‖ := by
    have hp := zero_le_one.trans (D.weight_ge i)
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun y => ?_
    rw [he,Real.norm_eq_abs]
    exact hc _ _ (by positivity) (smooth (a.mode i).1) (D.distances s i (a.mode i)) y v
  have hw (i) := zero_le_one.trans (D.weight_ge i)
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg (pow_nonneg (hw i) _)
    (norm_nonneg _)) ?_ ((a.summable (m+1)).mul_left (K * ‖v‖))
  intro i
  exact (mul_le_mul_of_nonneg_left (hb i) (pow_nonneg (hw i) m)).trans_eq (by ring)

end Decomposition

end
end PolarHeat.Riemann.Modes
