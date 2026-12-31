/-
A topological group structure on the covering space for which the projection is a homomorphism.
-/
import PolarHeat.GroupLiftLaws

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {X Y : Type} [MetricSpace X] [MetricSpace Y] [Group X]
    {p : Y → X}

variable {u : Y} (b : LiftOps p u) [PreconnectedSpace Y] (c : LocalCover p) (h : p u = 1)

namespace LiftOps
include b c

include h

abbrev group (b : LiftOps p u) (c : LocalCover p) (h : p u = 1) : Group Y where
  mul := b.m
  inv := b.i
  one := u
  mul_assoc := b.assoc c
  one_mul := b.one_mul c h
  mul_one := b.mul_one c h
  inv_mul_cancel := b.cancel c h

theorem topology : letI := b.group c h
    IsTopologicalGroup Y ∧ ∃ F : Y →* X, (F : Y → X) = p := by
  letI := b.group c h
  haveI : ContinuousMul Y := ⟨b.cm⟩
  haveI : ContinuousInv Y := ⟨b.ci⟩
  exact ⟨{},⟨⟨⟨p,h⟩,b.mul⟩,rfl⟩⟩

end LiftOps

end
end PolarHeat.Riemann
