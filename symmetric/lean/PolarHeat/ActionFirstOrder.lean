/-
Uniform first-order time expansion from any nonnegative time, including zero, on a compact manifold.
-/
import PolarHeat.ActionGenerator
import PolarHeat.HomogeneousLimitData
import PolarHeat.HeatContinuity

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [IsManifold 𝓘(ℝ,E) ∞ X] {f u : X → ℝ} {p x : X} {z : E}
open Geometry

variable [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open Metric

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    {K : ℝ → X → X → ℝ} (k : HeatKernel E μ K)

open Real
namespace HeatKernel
include k

variable {s t ε : ℝ}

lemma change_times (hf : Continuous f) (he : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ s t : ℝ, 0 ≤ s → 0 < t → t < δ → ∀ p,
      |action μ K f (t+s) p - action μ K f s p| ≤ ε := by
  haveI := k.volume.1
  haveI := k.support
  have hc : ContinuousOn (Function.uncurry (action μ K f))
      (Set.Icc (0:ℝ) 1 ×ˢ Set.univ) :=
    (k.solves f hf).continuous.mono (fun _ hp => ⟨hp.1.1,hp.2⟩)
  obtain ⟨δ,hδ,hb⟩ := strip_uniform hc he
  refine ⟨min δ 1,lt_min hδ one_pos,?_⟩
  intro s t hs ht hp
  apply k.walk_semigroup.change hs ht hf
  intro y
  have hx := hb t ⟨ht.le,(lt_min_iff.mp hp).2.le⟩ 0 ⟨le_rfl,zero_le_one⟩
    (by simpa [Real.dist_eq,abs_of_pos ht] using (lt_min_iff.mp hp).1) y
  rw [Real.dist_eq,show action μ K f 0 y = f y by simp [action]] at hx
  exact hx.le

theorem action_first_order (hf : Twice E f) (he : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ s : ℝ, 0 ≤ s → ∀ p,
      |action μ K f (t+s) p - action μ K f s p - t * laplacian E (action μ K f s) p| ≤ t*ε := by
  obtain ⟨δ,hδ,hb⟩ := k.change_times hf.continuous_laplacian he
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht s hs p
  have hh := k.solves _ hf.smooth.continuous
  have hc : ContinuousOn (fun r => action μ K f r p) (Set.Icc s (t+s)) :=
    hh.continuous.comp ((continuous_id.prodMk (continuous_const (y := p))).continuousOn)
      (fun _ ha => ⟨hs.trans ha.1,Set.mem_univ _⟩)
  have hd (r) (hr : r ∈ Set.Ioo s (t+s)) := k.action_derivative hf (hs.trans_lt hr.1) p
  obtain ⟨u,hu,he'⟩ := exists_hasDerivAt_eq_slope _ _ (lt_add_of_pos_left _ ht.1) hc hd
  rw [add_sub_cancel_right,eq_div_iff ht.1.ne'] at he'
  have hu' := hb s (u-s) hs (sub_pos.mpr hu.1) (by linarith [hu.2,ht.2]) p
  rw [sub_add_cancel] at hu'
  rw [k.commute_laplacian hf hs,← he',mul_comm _ t,← mul_sub,abs_mul,abs_of_pos ht.1]
  exact mul_le_mul_of_nonneg_left hu' ht.1.le

end HeatKernel

end
end PolarHeat.Riemann
