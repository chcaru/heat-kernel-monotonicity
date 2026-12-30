/-
The diagonal power limit and an upper bound with a capped squared distance.
-/
import PolarHeat.LocalComparison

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

variable {n : ℕ}

namespace LocalTrial
variable (h : LocalTrial E p u f d R C n) (k : HeatKernel E μ K)
    (a : Initial μ K u (fun t x => K t x p * m))
include h k a

omit [BorelSpace X] in
theorem limit (hm : 0 < m) :
    Tendsto (fun t => t^d * K t p p) (𝓝[>] (0:ℝ)) (𝓝 (1/m)) := by
  have ht := tendsto_nhdsWithin_of_tendsto_nhds
    (s := Set.Ioi (0:ℝ)) (tendsto_id (x := 𝓝 (0:ℝ)))
  have hu := ((ht.pow (n+1)).mul h.diagonal).add (ht.mul (gaussian_power h.gap d))
  simp only [zero_pow (Nat.succ_ne_zero _),zero_mul,zero_add,id_eq] at hu
  have hw : Tendsto (fun t => t^d * (u t p - K t p p * m)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hu
    filter_upwards [h.comparison k a,self_mem_nhdsWithin] with t hb hp
    change 0 < t at hp
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (rpow_pos_of_pos hp d)]
    exact (mul_le_mul_of_nonneg_left (hb p) (rpow_pos_of_pos hp d).le).trans_eq (by ring)
  have hh := (h.diagonal.sub hw).div_const m
  rw [sub_zero] at hh
  exact hh.congr (fun t => by field_simp;ring)

theorem bound_at (hm : 0 < m) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y, |K t y p| ≤
      ((2*C+1)/m) * t^(-d) * exp (-min (dist y p ^ 2) R / (4*t)) := by
  filter_upwards [h.comparison k a,h.bound,Ioo_mem_nhdsGT one_pos] with t hb hc ht y
  have hp := ht.1
  have h₁ := mul_le_of_le_one_left (hc y).1 (pow_le_one₀ (n := n+1) hp.le ht.2.le)
  let F := exp (-min (dist y p ^ 2) R / (4*t))
  have hf : 0 ≤ F := (exp_pos _).le
  have h₂ : u t y ≤ C * t^(-d) * F := by
    have := h.constant
    refine (hc y).2.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity))
    exact div_le_div_of_nonneg_right (neg_le_neg (min_le_left _ _)) (by positivity)
  have h₃ : t * exp (-R/(4*t)) ≤ t^(-d) * F :=
    mul_le_mul (ht.2.le.trans (one_le_rpow_of_pos_of_le_one_of_nonpos hp ht.2.le
      (neg_nonpos.mpr h.dim))) (exp_le_exp.mpr (div_le_div_of_nonneg_right
        (neg_le_neg (min_le_right _ _)) (by positivity))) (exp_pos _).le (by positivity)
  rw [abs_of_nonneg (k.nonneg hp y p)]
  apply le_of_mul_le_mul_right _ hm
  calc
    _ ≤ 2*(C * t^(-d) * F) + t^(-d) * F := by linarith [(abs_le.mp (hb y)).1]
    _ = _ := by unfold F; field_simp
end LocalTrial
end
end PolarHeat.Riemann
