/-
The period cover carries the same restricted root list and Jacobi frame, with precisely the smaller period lattice.
-/
import PolarHeat.LiftRays
import PolarHeat.LiftInitialFrame

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open PDE
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    (q : Restricted E X Q Λ) (s : Symmetric E X)

variable {D : Submodule ℤ V}

variable {Y : Type} [MetricSpace Y] [ChartedSpace E Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,E) y)]
    {p : Y → X} (c : SmoothCover E p)
    {s₀ : X → X} (d : FlatLift p (q.expo ∘ q.J.axis) s₀ D)

include c d in
theorem Restricted.lift_presentation :
    ∃ r : Restricted E Y Q D, r.expo ∘ r.J.axis = d.axis := by
  obtain ⟨g,hg,hp,hf⟩ := q.lift_exponential c d
  have he : g 0 = d.axis 0 := by rw [← hf,Function.comp_apply,map_zero]
  refine ⟨{ simple := q.simple
            nonzero := q.nonzero
            J := q.J
            expo := g
            smooth := hg
            initial := q.lift_initial c hg hp
            rays := ?_
            periods := ?_
            jacobi := ?_ },hf⟩
  · intro w
    apply c.metric.ray (hg.continuous.comp (continuous_id.smul continuous_const))
    change Geodesic ‖w‖ (fun t : ℝ => (p ∘ g) (t • w))
    rw [hp]
    exact q.rays w
  · intro v
    rw [he,show g (q.J.axis v) = d.axis v from congrFun hf v,d.same,sub_zero]
  intro v w
  rw [q.lift_norm c hg hp]
  exact q.jacobi _ _
end
end PolarHeat.Riemann
