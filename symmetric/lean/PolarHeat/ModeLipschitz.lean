/-
The global Lipschitz bound in terms of the sup norm and a polynomial in the rate.
-/
import PolarHeat.ModeEvolution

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

def weight (i : Rate E X) := (i.1 + 1) * (D.size i + 1)

omit [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [BorelSpace X] [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] in
lemma weight_ge (i : Rate E X) : 1 ≤ D.weight i := by
  have hn := nonneg i
  have hs : 0 ≤ D.size i := by unfold size; positivity
  exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)

theorem distances (s : Symmetric E X) (i : Rate E X) (hf : f ∈ space E X i.1) (x y : X) :
    |f x - f y| ≤ D.weight i * ‖f‖ * dist x y := by
  refine s.spatial (smooth hf.1) (fun z => ?_) x y
  have h := D.law.pointwise (D.p i) (D.stable i) (Modes.part le_rfl) (D.project i f) z
  have he : D.j i (D.project i f) = f := D.same i hf
  rw [he] at h
  have hn := nonneg i
  have hs : 0 ≤ D.size i := by unfold size; positivity
  have hw := D.weight_ge i
  have ha : i.1 * D.size i ≤ D.weight i := by unfold weight; nlinarith
  have hb := ha.trans (show D.weight i ≤ D.weight i ^ 2 by nlinarith)
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (zero_le_one.trans hw) (norm_nonneg _),h.trans ?_⟩
  rw [mul_pow,mul_comm (D.weight i ^ 2)]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (D.project_norm i f) 2)
    hb (by positivity) (sq_nonneg _)

omit [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [BorelSpace X] [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] in
theorem polynomial : ∃ C > (0:ℝ), ∀ i, D.weight i ≤
    C * (i.1+1)^(finrank ℝ E + 1) := by
  obtain ⟨C,hC,h⟩ := D.count.growth
  refine ⟨C+1,by positivity,fun i => ?_⟩
  have hn : 1 ≤ i.1 + 1 := le_add_of_nonneg_left (nonneg i)
  have hc := add_le_add ((D.bound i).trans (h _ (nonneg i))) (one_le_pow₀ hn
    (n := finrank ℝ E))
  rw [weight,pow_succ,← mul_assoc,add_mul C,one_mul,mul_comm (i.1+1)]
  exact mul_le_mul_of_nonneg_right hc (zero_le_one.trans hn)

end Decomposition

end
end PolarHeat.Riemann.Modes
