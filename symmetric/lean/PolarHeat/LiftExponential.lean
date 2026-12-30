/-
Lift the whole exponential from its simply connected vector space and match the prescribed lifted flat.
-/
import PolarHeat.SmoothCover
import PolarHeat.ManifoldList
import PolarHeat.FlatLift
import Mathlib.Topology.Homotopy.Lifting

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
theorem Restricted.lift_exponential :
    ∃ g : q.J.E → Y, ContMDiff 𝓘(ℝ,q.J.E) 𝓘(ℝ,E) ∞ g ∧ p ∘ g = q.expo ∧
      g ∘ q.J.axis = d.axis := by
  let f : C(q.J.E,X) := ⟨q.expo,q.smooth.continuous⟩
  have h₀ : p (d.axis 0) = f 0 := by rw [d.projects,Function.comp_apply,map_zero];rfl
  obtain ⟨g,⟨hg,hp⟩,_⟩ := d.covering.existsUnique_continuousMap_lifts f 0 _ h₀
  refine ⟨g,fun z => c.lift g.continuous.continuousAt (by rw [hp];exact q.smooth z),hp,?_⟩
  apply d.covering.eq_of_comp_eq (g.continuous.comp q.J.axis.continuous) d.continuous _ 0
  · rw [Function.comp_apply,map_zero,hg]
  exact funext fun v => (congrFun hp (q.J.axis v)).trans (d.projects v).symm
end
end PolarHeat.Riemann
