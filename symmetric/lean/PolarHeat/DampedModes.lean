/-
The differentiated series for the positive-time action of the heat kernel.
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

def damped (f : C(X,ℝ)) (t : ℝ) (i : Rate E X) := Real.exp (-i.1*t) • D.part i f

section
omit [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [μ.IsOpenPosMeasure]

lemma damped_apply (f : C(X,ℝ)) (t : ℝ) (i : Rate E X) (x : X) :
    D.damped f t i x = D.part i f x * Real.exp (-i.1*t) := by
  rw [damped,ContinuousMap.smul_apply,smul_eq_mul,mul_comm]

lemma damped_mode (f : C(X,ℝ)) (t : ℝ) (i : Rate E X) :
    D.damped f t i ∈ space E X i.1 :=
  (space E X i.1).smul_mem _ (D.system i _)

end

lemma damped_sum (f : C(X,ℝ)) (ht : 0 < t) :
    Summable (fun i => D.weight i ^ 2 * ‖D.damped f t i‖) := by
  obtain ⟨C,hC,h⟩ := D.polynomial
  let m := finrank ℝ E + 1
  refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (sq_nonneg _) (norm_nonneg _))
    ?_ ((D.trace ht (m*2)).mul_left (C ^ 2 * ‖f‖))
  intro i
  rw [damped,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
  have hw := zero_le_one.trans (D.weight_ge i)
  refine (mul_le_mul (pow_le_pow_left₀ hw (h i) 2) (mul_le_mul_of_nonneg_left
    (D.part_bound i f) (Real.exp_pos _).le) (by positivity) (sq_nonneg _)).trans_eq ?_
  unfold m
  rw [pow_mul,mul_pow]
  ring

theorem spatial (s : Symmetric E X) (f : C(X,ℝ)) (ht : 0 < t) (x : X) :
    JetSum (fun i => inChart E (D.damped f t i) x)
      (inChart E (action μ D.heat f t) x) (chartAt E x x) := by
  refine D.series s (D.damped_mode f t) ?_ (D.damped_sum f ht) x
  intro y
  simp_rw [D.damped_apply]
  exact D.action_sum f ht y

end Decomposition

end
end PolarHeat.Riemann.Modes
