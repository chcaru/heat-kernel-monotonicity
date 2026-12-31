/-
Farther first derivatives are negligible compared with nearer ones along the same segment.
-/
import PolarHeat.SegmentHeatSample
import PolarHeat.DerivativeInterpolation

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

theorem Symmetric.sample_sign (hc : Segment c) (h : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ c)
    (hd : 0 < dist (c 0) (c 1)) (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), sample K c a t < 0 := by
  haveI := s.compact
  haveI := s.manifold
  haveI := s.distance
  haveI := s.tensor
  have l := s.sample_limit k hc h ha
  filter_upwards [self_mem_nhdsWithin,l.eventually (gt_mem_nhds
    (neg_lt_zero.mpr (mul_pos ha.1 (sq_pos_of_pos hd))))] with t ht he
  change 0 < t at ht
  by_contra! hs
  exact he.not_ge (mul_nonneg (by positivity) (div_nonneg hs (k.positive ht _ _).le))

theorem Symmetric.separate (hc : Segment c) (h : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ c)
    (hd : 0 < dist (c 0) (c 1)) : Samples.Separate (sample K c) := by
  haveI := s.compact
  haveI := s.manifold
  haveI := s.distance
  haveI := s.tensor
  refine ⟨fun a ha => s.sample_sign k hc h hd ha,?_⟩
  intro a ha b hb
  have hp : b ∈ Set.Ioo (0:ℝ) 1 := ⟨ha.1.trans hb.1,hb.2⟩
  have he : dist (c 0) (c a) < dist (c 0) (c b) := by
    rw [interior_distance hc (Set.Ioo_subset_Icc_self ha),
      interior_distance hc (Set.Ioo_subset_Icc_self hp)]
    exact mul_lt_mul_of_pos_right hb.1 hd
  have hn := (neg_lt_zero.mpr (mul_pos ha.1 (sq_pos_of_pos hd))).ne
  have l := ((s.sample_limit k hc h hp).div (s.sample_limit k hc h ha) hn).mul
    (s.heat_ratio k he)
  rw [mul_zero] at l
  apply l.congr'
  filter_upwards [self_mem_nhdsWithin,s.sample_sign k hc h hd ha] with t ht hD
  change 0 < t at ht
  have hx := k.positive ht (c 0) (c a)
  have hy := k.positive ht (c 0) (c b)
  simp only [Pi.div_apply]
  field_simp
end
end PolarHeat.Riemann
