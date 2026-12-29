/-
The metric data used in the list of spaces. Discreteness follows from the local distance rule.
-/
import PolarHeat.RadialSpectrum
import PolarHeat.RotatingWalls

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Deck MeasureTheory

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L Q : Submodule ℤ V} {X : Type} [MetricSpace X] {K : ℝ → X → X → ℝ}


/-- No heat equation or kernel enters these geometric coordinates. -/
structure MetricRoots (X : Type) [MetricSpace X] (R : ι → Factor V) (L : Submodule ℤ V) where
  M : LocalFlats X L
  T : Transvection M
  complete : M.CompleteChart T.chart
  D : RadialMetric R T
  rot : ∀ i, Rotation T.chart (axis R i) T.pole
  weyl : Weyl R

namespace MetricRoots

lemma discrete (g : MetricRoots X R L) : DiscreteTopology L := by
  refine discreteTopology_iff_isOpen_singleton.mpr (fun a => ?_)
  suffices ({a} : Set L) = Metric.ball a g.M.r by rw [this];exact Metric.isOpen_ball
  ext b
  constructor
  · rintro rfl
    exact Metric.mem_ball_self g.M.positive
  intro h
  change dist (b:V) a < g.M.r at h
  rw [dist_eq_norm] at h
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  rw [← g.M.small _ _ g.T.mem _ _ h]
  have hc (v : L) : g.T.chart v = g.T.pole := by
    simpa [g.M.center _ _ g.T.mem] using
      (g.M.period _ _ g.T.mem (v:V) v v.property).symm
  rw [hc,hc,dist_self]

end MetricRoots
end
end PolarHeat
