/-
A Lie group law on the original Riemannian manifold, with its distance invariant on both sides.
-/
import PolarHeat.SmoothOrbitLaw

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

variable (x : X)
open Geometry Parameters

variable {D : TangentSpace 𝓘(ℝ,E) x →L[ℝ] H →L[ℝ] H}
    (d : (R.pair h x).SideCorrection D)

local notation "I" => 𝓘(ℝ,E)
local notation "T" => TangentSpace 𝓘(ℝ,E) x
local notation "q" => R.orbit h x

include d in
theorem group_law : ∃ _ : Group X, LieGroup I ∞ X ∧ (1:X) = x ∧
    (∀ a : X, Isometry (fun z => a * z)) ∧ (∀ a : X, Isometry (fun z => z * a)) := by
  letI := d.group q
  haveI : ContMDiffMul I ∞ X := { contMDiff_mul := R.product_smooth h x d }
  exact ⟨inferInstance,⟨isometry_smooth ((q).move (R.pair h x).S)⟩,rfl,d.iso_left q,d.iso_right q⟩

end Reflections
end
end PolarHeat.Riemann
