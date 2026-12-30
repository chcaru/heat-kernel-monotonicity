/-
The sharp Gaussian lower estimate extends across the entire cut locus on a compact manifold.
-/
import PolarHeat.RangeBisection
import PolarHeat.CompactSmallBalls
import PolarHeat.GlobalHinge
import PolarHeat.CompactPositivity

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

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
open scoped ENNReal

variable [CompactSpace X] {K : ℝ → X → X → ℝ} {t s : ℝ}
namespace HeatKernel
variable (k : HeatKernel E μ K)
include k

open Bridge Real Metric

omit k [FiniteDimensional ℝ E] in
lemma half_weight (ht : 0 < t) : (t/2)^halfDim E ≤ t^halfDim E :=
  rpow_le_rpow (half_pos ht).le (half_lt_self ht).le (by unfold halfDim;positivity)

theorem global_lower : Lower K (fun t => t^halfDim E) := by
  haveI := k.volume.1
  obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure μ
  obtain ⟨ρ,hρ,h⟩ := k.short_lower
  obtain ⟨C,hC,hg⟩ := quadratic_gap (E := E) (X := X)
  have aux (n : ℕ) : LowerRange K (fun t => t^halfDim E) ((3/2)^n*ρ) := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact ih.with_constant hC (by positivity) (k.stationary x)
        (fun t ht => rpow_pos_of_pos ht _) (fun _ ht => half_weight ht)
        k.volume.small_balls (segments E) hg
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (diam (Set.univ : Set X)/ρ)
    (show (1:ℝ) < 3/2 by norm_num)
  obtain ⟨A,hA,ha⟩ := aux n
  exact ⟨A,hA,ha.mono fun _ ht x y => ht _ _
    ((dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ x)
      (Set.mem_univ y)).trans ((div_lt_iff₀ hρ).mp hn).le)⟩

theorem midpoint_bounds (a z : X) : LocalBounds μ K (fun t => t^halfDim E) a z := by
  haveI := k.volume.1
  obtain ⟨A,hA,h⟩ := k.global_lower
  obtain ⟨C,hC,hg⟩ := quadratic_gap (E := E) (X := X)
  obtain ⟨U,hU,hu⟩ := k.volume.small_balls
  refine ⟨?_,A,C,U,hA,hC.le,hU,fun b hb => ⟨Eventually.of_forall (hg _ _ _ hb),
    hu.mono (fun t ht => ht b),?_⟩⟩
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    have hp := rpow_pos_of_pos ht.1 (halfDim E)
    exact ⟨hp,by rw [abs_of_pos hp];exact rpow_le_one ht.1.le ht.2.le (by unfold halfDim; positivity)⟩
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ p y, A ≤ t^halfDim E *
      exp (dist p y ^ 2 / (2*t)) * K (t/2) p y := by
    filter_upwards [half_time.eventually h,self_mem_nhdsWithin] with t ht hp p y
    change 0 < t at hp
    have hi := ht p y
    rw [scale,Bridge.energy,show dist p y ^ 2 / 2 / (2*(t/2)) = dist p y ^ 2 / (2*t) by ring] at hi
    exact hi.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (half_weight hp) (exp_pos _).le) (k.nonneg (half_pos hp) _ _))
  filter_upwards [tendsto_fst.eventually hh] with q hq
  exact ⟨hq a q.2,hq q.2 z⟩

end HeatKernel
end
end PolarHeat.Riemann
