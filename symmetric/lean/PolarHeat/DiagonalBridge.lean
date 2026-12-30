/-
Recover all moving-source bridge hypotheses from ordinary diagonal data and the compact spectral resolution.
-/
import PolarHeat.NearJoint
import PolarHeat.ExtendJoint
import PolarHeat.LocalBounds
import PolarHeat.RegularMidpoints

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace
open PDE MeasureTheory Metric Module Bridge

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V}
    {X : Type} [MetricSpace X] {L : Submodule ℤ V}
    {M : LocalFlats X L} {T : Transvection M}
    {a b x y : X} {r t s h : ℝ}


variable {K : ℝ → X → X → ℝ} [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] [CompactSpace X] [FiniteDimensional ℝ V]

theorem LaplaceData.spatial_bridge (p : LaplaceData μ K) (D : RadialMetric R T) (q : CentralForm R L)
    (g : DiagonalValue T K) (d : SpeedComparison (onFlat T K)) : BridgeInput T μ K (diagWeight K T.pole) := by
  have h := lower_all p D g (p.path_estimates D 0 0 0).1
  refine ⟨fun t ht => (weight_size p T.S M.joining ht _).1,local_bounds p D g h _,?_⟩
  intro x v w
  obtain ⟨k,u⟩ := p.path_estimates D x v w
  have hc : Continuous (pathIn T.chart x v w) := T.continuous.comp
    (show Continuous (fun s : ℝ => x + s • v - w) by fun_prop)
  have hb (s t : ℝ) : dist (pathIn T.chart x v w (s+t)) (pathIn T.chart x v w s) ≤ ‖v‖ * |t| := by
    refine (M.short T.mem _ _).trans_eq ?_
    rw [show x + (s+t) • v - w - (x + s • v - w) = t • v by module,norm_smul,
      Real.norm_eq_abs,mul_comm]
  obtain ⟨ρ,hρ,hn⟩ := near_joint p D q d k hc (norm_nonneg v) hb
  refine extend_joint T.S M.joining k u ?_ h hρ hn _
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact weight_size p T.S M.joining ht _

theorem LaplaceData.bridge (p : LaplaceData μ K) (D : RadialMetric R T) (q : CentralForm R L)
    (g : GaussianInput T K) : BridgeInput T μ K (diagWeight K T.pole) :=
  p.spatial_bridge D q g.diagonal g.localLog.difference

end
end PolarHeat
