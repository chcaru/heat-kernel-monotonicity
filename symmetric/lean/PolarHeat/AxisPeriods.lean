/-
The period lattice on each curvature-flat tangent space is exactly the return set.
-/
import PolarHeat.ExponentialFlatCoordinates
import PolarHeat.RealizedMetricRoots

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : X → H}

open Representation Representation.Full MatrixFlow

namespace Reflections

variable (R : Reflections E X) (h : Full E b)
    {x : X} {A B : H →L[ℝ] H}

variable [FiniteDimensional ℝ H] [CompactSpace X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

attribute [local instance] tangentFinite

open Metric Set

variable (x : X) (F : Submodule ℝ (TangentSpace 𝓘(ℝ,E) x))

include R h

theorem axis_periods (hf : FlatAxes E x F.subtypeₗᵢ) :
    ∃ (L : Submodule ℤ F) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L),
    (∀ v : F, v ∈ L ↔ Endpoint E x v x) ∧
    (∀ v w, dist ((R.orbit h x).chart F v) ((R.orbit h x).chart F w) =
      dist (proj L v) (proj L w)) ∧ FlatMap ((R.orbit h x).chart F) := by
  let q := R.orbit h x
  let M := R.pair h x
  have hp := (R.axes_iff h x F).mp hf
  haveI := M.root_finite hp
  letI : Fintype (M.Root F) := Fintype.ofFinite _
  let g := R.metricRoots h x hp
  haveI := g.discrete
  haveI := g.full
  refine ⟨M.periods hp,g.discrete,g.full,?_,?_,?_⟩
  · intro v
    rw [R.endpoint h x,M.period_iff hp]
    change M.point v = M.o ↔ q.o = q.exp v
    rw [← q.image,← q.center,q.inj.eq_iff,eq_comm]
  · intro v w
    rw [q.chart_dist hp,(q.flats hp).distance (q.chart_base F) (v-w),dist_eq_norm,← map_sub]
  obtain ⟨r,hr,_,he⟩ := q.short
  intro v
  refine ⟨r/2,half_pos hr,fun a ha b hb => ?_⟩
  have hh : dist a b < r := (dist_triangle_right a b v).trans_lt (by
    rw [mem_ball] at ha hb;linarith)
  rw [q.chart_dist hp,SymmetricPair.Orbit.chart,he _ (by rwa [dist_eq_norm] at hh)]
  rfl

end Reflections
end
end PolarHeat.Riemann
