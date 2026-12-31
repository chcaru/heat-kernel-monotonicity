/-
Lift multiplication and inversion with a prescribed identity above the group identity.
-/
import PolarHeat.SquareContraction

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {X Y : Type} [MetricSpace X] [MetricSpace Y] [Group X]
    {p : Y → X}

structure LiftOps (p : Y → X) (u : Y) where
  m : Y → Y → Y
  i : Y → Y
  cm : Continuous (Function.uncurry m)
  ci : Continuous i
  unit : m u u = u
  inv : i u = u
  mul : ∀ a b, p (m a b) = p a * p b
  inverse : ∀ a, p (i a) = (p a)⁻¹

theorem LocalCover.ops [IsTopologicalGroup X] [SimplyConnectedSpace Y]
    [LocallyPathConnectedSpace Y] [LocallyPathConnectedSpace (Y × Y)] (c : LocalCover p)
    {u : Y} (h : p u = 1) : Nonempty (LiftOps p u) := by
  have hp := c.2.1.continuous
  let f : C(Y × Y,X) := ⟨fun z => p z.1 * p z.2,
    (hp.comp continuous_fst).mul (hp.comp continuous_snd)⟩
  let g : C(Y,X) := ⟨fun y => (p y)⁻¹,hp.inv⟩
  haveI := simply_square (Y := Y)
  obtain ⟨m,⟨hm,hm'⟩,-⟩ := c.2.1.existsUnique_continuousMap_lifts f (u,u) u (by simp [f,h])
  obtain ⟨i,⟨hi,hi'⟩,-⟩ := c.2.1.existsUnique_continuousMap_lifts g u u (by simp [g,h])
  exact ⟨⟨fun a b => m (a,b),i,m.continuous,i.continuous,hm,hi,
    fun a b => congrFun hm' (a,b),fun a => congrFun hi' a⟩⟩

end
end PolarHeat.Riemann
