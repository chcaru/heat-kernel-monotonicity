/-
A compact connected flat lift with a pointed reflection has a symmetric Riemannian realization.
-/
import PolarHeat.LiftGlobalSymmetry
import PolarHeat.FlatLift

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

namespace Pullback

variable {Y : Type} [TopologicalSpace Y] {p : Y → X}
open Set

variable [CompactSpace Y] [ConnectedSpace Y] [T2Space Y]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {V : Type} [NormedAddCommGroup V] {Q : Submodule ℤ V} {f : V → X}

theorem realize (s : Symmetric E X) (A : Reflections E X)
    (d : FlatLift p f (A.s (f 0)) Q) :
    ∃ (Z : Type) (_ : MetricSpace Z) (_ : ChartedSpace E Z)
      (_ : RiemannianBundle (fun z : Z => TangentSpace 𝓘(ℝ,E) z)) (proj : Z → X),
      Symmetric E Z ∧ SmoothCover E proj ∧ Nonempty (FlatLift proj f (A.s (f 0)) Q) := by
  haveI := s.connected
  haveI := s.distance
  haveI := s.manifold
  haveI := s.tensor
  let h := d.covering.isLocalHomeomorph
  have ho : Function.Surjective p :=
    range_eq_univ.mp ((show IsClopen (range p) from
      ⟨(isCompact_range h.continuous).isClosed,h.isOpenMap.isOpen_range⟩).eq_univ (range_nonempty _))
  letI := charts E h
  letI := tensor E h
  letI := distance E h
  haveI := intrinsic E h
  let e := smooth_cover E h d.covering ho
  refine ⟨Y,inferInstance,inferInstance,inferInstance,p,?_,e,⟨d⟩⟩
  refine ⟨inferInstance,inferInstance,manifold E h,smooth_tensor E h,
    continuous_tensor E h,intrinsic E h,e.global s A d.cont_flip d.fix ?_⟩
  intro y
  rw [d.action,d.projects]
end Pullback
end
end PolarHeat.Riemann
