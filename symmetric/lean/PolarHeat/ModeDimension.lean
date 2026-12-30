/-
The diagonal of an invariant finite-rank orthogonal projector equals its rank.
-/
import PolarHeat.DenseSpectrum

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Modes
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {W W' : Submodule ℝ C(X,ℝ)} {f g : C(X,ℝ)}

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

variable {j : H →ₗ[ℝ] C(X,ℝ)}

open Module

lemma diagonal (q : Law μ) (p : System μ W j) (h : Stable E W) (x : X) :
    ‖value j x‖ ^ 2 = finrank ℝ H := by
  let b := stdOrthonormalBasis ℝ H
  have hx (y : X) : ‖value j x‖ ^ 2 = ∑ i, j (b i) y * j (b i) y := by
    obtain ⟨S⟩ := q.symmetric
    obtain ⟨e,rfl⟩ := Walk.transit S q.joined x y
    simp only [← value_apply,← sq,b.sum_sq_inner_left]
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,value_apply,value_apply]
    exact (p.gram h q.invariant e x x).symm
  have hs (i) : (∫ y, j (b i) y * j (b i) y ∂μ) = 1 := by
    rw [← p.dot,real_inner_self_eq_norm_sq,b.norm_eq_one,one_pow]
  have ht (i) : Integrable (fun y => j (b i) y * j (b i) y) μ :=
    Walk.int ((j (b i)).continuous.mul (j (b i)).continuous) μ
  have he := congrArg (fun f : X → ℝ => ∫ y, f y ∂μ) (funext hx)
  rw [integral_const,integral_finsetSum _ (fun i _ => ht i)] at he
  simpa [hs] using he

lemma value_self (q : Law μ) (p : System μ W j) (h : Stable E W) (x : X) :
    j (value j x) x = finrank ℝ H := by
  rw [← value_apply,real_inner_self_eq_norm_sq,diagonal q p h]

end
end PolarHeat.Riemann.Modes
