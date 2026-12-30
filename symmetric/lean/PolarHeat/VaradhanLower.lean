/-
The uniform lower half of the logarithmic small-time limit in the Δ convention.
-/
import PolarHeat.CompactLower
import PolarHeat.ManifoldGaussian

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (s : Symmetric E X) (k : HeatKernel E μ K)
include s k
open Real Geometry Bridge

theorem Symmetric.log_lower {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x y, 0 < K t x y ∧ -ε < 4*t * log (K t x y) + dist x y^2 := by
  haveI := s.compact
  haveI := s.connected
  haveI := s.manifold
  haveI := s.distance
  haveI := s.tensor
  obtain ⟨A,hA,ha⟩ := k.global_lower
  have h : Tendsto (fun t : ℝ => 4*t * log A) (𝓝[>] 0) (𝓝 0) := by
    simpa using! (((continuous_const.mul continuous_id).mul continuous_const :
      Continuous (fun t => 4*t * log A)).continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  filter_upwards [ha,h.eventually (lt_mem_nhds (neg_lt_zero.mpr he)),Ioo_mem_nhdsGT one_pos]
    with t ht hh hp x y
  have hs : 0 < t := hp.1
  have hw := ht x y
  rw [scale,Bridge.energy,show dist x y ^ 2 / 2 / (2*t) = dist x y ^ 2 / (4*t) by ring] at hw
  have hu : A ≤ exp (dist x y ^ 2 / (4*t)) * K t x y := by
    rw [mul_assoc] at hw
    exact hw.trans (mul_le_of_le_one_left (mul_nonneg (exp_pos _).le (k.nonneg hs _ _))
      (rpow_le_one hs.le hp.2.le (by unfold halfDim; positivity)))
  have h₀ := pos_of_mul_pos_right (hA.trans_le hu) (exp_pos _).le
  refine ⟨h₀,hh.trans_le ?_⟩
  have hj := mul_le_mul_of_nonneg_left (log_le_log hA hu) (by positivity : 0 ≤ 4*t)
  rwa [log_mul (exp_pos _).ne' h₀.ne',log_exp,mul_add,mul_div_cancel₀ _ (by positivity : 4*t ≠ 0),
    add_comm] at hj
end
end PolarHeat.Riemann
