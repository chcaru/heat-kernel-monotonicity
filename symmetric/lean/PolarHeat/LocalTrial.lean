/-
Positivity and existence of the leading mass of a local trial kernel.
-/
import PolarHeat.GaussianPowers
import PolarHeat.TrialBarrier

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

/-- Local, verifiable conditions on a cutoff expansion at a pole.
The power index specifies the desired relative accuracy. -/
structure LocalTrial (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)] (p : X)
    (u f : ℝ → X → ℝ) (d R C : ℝ) (n : ℕ) : Prop extends Trial E u f where
  dim : 0 ≤ d
  gap : 0 < R
  constant : 0 ≤ C
  diagonal : Tendsto (fun t => t^d * u t p) (𝓝[>] (0:ℝ)) (𝓝 1)
  bound : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y, 0 ≤ u t y ∧
    u t y ≤ C * t^(-d) * exp (-(dist y p ^ 2)/(4*t))
  error : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y, |f t y| ≤ 1 ∧
    2 * |f t y| ≤ t^n * u t y + exp (-R/(4*t))

namespace LocalTrial
variable (h : LocalTrial E p u f d R C n)
include h

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem peak : ∀ᶠ t in 𝓝[>] (0:ℝ), t < u t p := by
  filter_upwards [h.diagonal.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num)),
    h.bound,Ioo_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num)] with t ht hb hs
  have hu := mul_le_of_le_one_left (hb p).1 (rpow_le_one hs.1.le
    (hs.2.le.trans (by norm_num)) h.dim)
  exact hs.2.trans (ht.trans_le hu)

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem far (δ : ℝ) (hδ : 0 < δ) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y, δ ≤ dist y p → u t y ≤ η := by
  have hv := (gaussian_power (sq_pos_of_pos hδ) (-d)).const_mul C
  rw [mul_zero] at hv
  filter_upwards [h.bound,hv.eventually (gt_mem_nhds hη),self_mem_nhdsWithin] with t ht hu hp y hy
  change 0 < t at hp
  rw [← mul_assoc] at hu
  have hc := h.constant
  exact (ht y).2.trans ((mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (div_le_div_of_nonneg_right (neg_le_neg (pow_le_pow_left₀ hδ.le hy 2))
      (by positivity))) (by positivity)).trans hu.le)

theorem initial (k : HeatKernel E μ K) (q : ∀ t, 0 < t → ∀ x y, K t x y = K t y x) :
    ∃ m > (0:ℝ), Initial μ K u (fun t x => K t x p * m) := by
  have hb := h.error.mono (fun t ht y => (ht y).1)
  obtain ⟨m,hm⟩ := h.mass_limit k q hb
  have hh : Concentrates μ u p m := ⟨h.bound.mono (fun t ht y => (ht y).1),hm,h.far⟩
  have hi := hh.initial (fun _ => h.time) k q
  obtain ⟨δ,hδ,hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hb
  obtain ⟨t,hp,ht⟩ := (h.peak.and (Ioo_mem_nhdsGT hδ)).exists
  exact ⟨m,h.positive_mass k hi ht.1 (fun s hs => hd ⟨hs.1,hs.2.trans ht.2⟩ |>
    fun hv y => (le_abs_self _).trans (hv y)) (by simpa using hp) (k.nonneg ht.1 p p),hi⟩

end LocalTrial
end
end PolarHeat.Riemann
