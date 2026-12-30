/-
Exact Gaussian rate with polynomial loss and uniform absorption of fixed powers.
-/
import PolarHeat.GaussianDoubling

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

variable {u v f g : ℝ → X → ℝ} {t : ℝ}

variable [CompactSpace X] [MeasurableSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    {s b : ℝ} {x : X} {ε : ℝ}

variable [BorelSpace X]

variable {p : X} {m : ℝ}

open Real Metric

variable {R d C : ℝ}

lemma gaussian_power (hR : 0 < R) (d : ℝ) :
    Tendsto (fun t : ℝ => t^d * exp (-R/(4*t))) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-d) (R/4)
    (by positivity)).comp tendsto_inv_nhdsGT_zero
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  rw [Function.comp_apply,inv_rpow ht.le,rpow_neg ht.le,inv_inv]
  congr 2
  ring

lemma gaussian_loss (he : 0 < ε) (C d : ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), C * t^d ≤ exp (ε/(4*t)) := by
  have hh := (gaussian_power he d).const_mul C
  rw [mul_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds one_pos)] with t ht
  rw [← div_le_one (exp_pos _),div_eq_mul_inv,← exp_neg,← neg_div,mul_assoc]
  exact ht.le

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem capped_of_pow
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x y,
      |K t x y| ≤ C * t^d * exp (-min (dist x y ^ 2) R / (4*t))) : Capped K R := by
  intro ε he
  filter_upwards [gaussian_loss he C d,h] with t ht hh x y
  refine (hh x y).trans ((mul_le_mul_of_nonneg_right ht (exp_pos _).le).trans_eq ?_)
  rw [← exp_add,← add_div,sub_eq_add_neg]

lemma gaussian_gain {a z : ℝ} (hz : a < z) (C d : ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), C * t^d * exp (-z/(4*t)) ≤ exp (-a/(4*t)) := by
  filter_upwards [gaussian_loss (sub_pos.mpr hz) C d] with t ht
  refine (mul_le_mul_of_nonneg_right ht (exp_pos _).le).trans_eq ?_
  rw [← exp_add,← add_div,show z-a + -z = -a by ring]
end
end PolarHeat.Riemann
