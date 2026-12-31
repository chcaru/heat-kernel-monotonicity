/-
Weak convergence to point evaluation with an explicit local oscillation bound.
-/
import PolarHeat.SeedAverage

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open Metric
variable (s : Symmetric E X) {x y z : X} {ε r t : ℝ}

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (k : HeatKernel E μ K)

variable [CompactSpace X]

namespace Seed

lemma oscillation (x : X) (g : C(X,ℝ)) (hr : 0 < r)
    (h : ∀ y, dist y x < r → dist (g y) (g x) ≤ ε) :
    dist (avg k x r g) (g x) ≤ ε := by
  haveI := k.volume.1
  let b := data μ x r
  have hb : ∫ y, b y ∂μ = 1 := unit k x r
  have he : avg k x r g - g x = ∫ y, b y * (g y - g x) ∂μ := by
    simp_rw [mul_sub]
    rw [integral_sub (f := fun y => b y * g y) (Walk.int (b.continuous.mul g.continuous) μ)
      ((Walk.int b.continuous μ).mul_const _),integral_mul_const,integral,hb,one_mul]
  rw [dist_eq_norm,he]
  have ha := norm_integral_le_of_norm_le (f := fun y => b y * (g y - g x))
    ((Walk.int b.continuous μ).mul_const ε) (ae_of_all _ (fun y => by
      rw [norm_mul,Real.norm_of_nonneg (nonneg k x r y)]
      by_cases hy : dist y x < r
      · exact mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm];exact h y hy) (nonneg k x r y)
      · have hz : b y = 0 := vanishes hr (by rw [dist_comm];exact le_of_not_gt hy)
        simp [show data μ x r y = 0 from hz,hz]))
  rwa [integral_mul_const,hb,one_mul] at ha

theorem tends (x : X) (g : C(X,ℝ)) :
    Tendsto (fun r => avg k x r g) (𝓝[>] 0) (𝓝 (g x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp (g.continuous.continuousAt (x := x))
    (ε/2) (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  exact (oscillation k x g hr.1 (fun y hy => (h (hy.trans hr.2)).le)).trans_lt
    (half_lt_self hε)

end Seed
end
end PolarHeat.Riemann
