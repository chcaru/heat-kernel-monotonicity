/-
The heat value at a farther point is negligible compared to that at a nearer point.
-/
import PolarHeat.VaradhanUniform

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open PDE
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    (q : Restricted E X Q Λ) (s : Symmetric E X)

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (k : HeatKernel E μ K)
include s k

open Real
variable {o x y : X} {c : ℝ → X} {a b : ℝ}

lemma Symmetric.log_point (o x : X) :
    Tendsto (fun t => 4*t * log (K t o x)) (𝓝[>] (0:ℝ)) (𝓝 (-(dist o x ^ 2))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [s.varadhan k ε hε] with t ht
  rw [Real.dist_eq,sub_neg_eq_add]
  exact ht o x

theorem Symmetric.heat_ratio (h : dist o x < dist o y) :
    Tendsto (fun t => K t o y / K t o x) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  haveI := s.compact
  haveI := s.manifold
  haveI := s.distance
  haveI := s.tensor
  have h' : -(dist o y ^ 2) - -(dist o x ^ 2) < 0 := by
    nlinarith [dist_nonneg (x:=o) (y:=x)]
  have l := Tendsto.neg_mul_atTop h' ((s.log_point k o y).sub (s.log_point k o x))
    tendsto_inv_nhdsGT_zero
  apply (Real.tendsto_exp_atBot.comp (l.atBot_div_const (by norm_num : (0:ℝ) < 4))).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  rw [Function.comp_apply,← mul_sub,mul_right_comm,mul_inv_cancel_right₀ ht.ne',
    mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0),exp_sub,
    exp_log (k.positive ht _ _),exp_log (k.positive ht _ _)]
end
end PolarHeat.Riemann
