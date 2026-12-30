/-
Fully aligned tangent frame at the base of a real B3 manifold.
-/
import PolarHeat.ShortBasisConstruction
import PolarHeat.MatchedRealAxes
import PolarHeat.SignedThreeDimension
import PolarHeat.CanonicalRoots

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

open PDE
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    (q : Restricted E X Q Λ)
    (e : q.J.E ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) (q.expo 0))
    (he : ∀ w : q.J.E, mfderiv 𝓘(ℝ,q.J.E) 𝓘(ℝ,E) q.expo 0 w = e w)
include he

attribute [local instance] tangentFinite

open Real ClassicalType
variable {ρ : ℝ} {n : ℕ} {c : Fin (2+1) → V}

theorem real_basis (a : Family ρ n 0 1 c Q) (hn : 0 < n) :
    (∃ f, (R.pair h (q.expo 0)).ShortBasis
      (fun i => π • (e.toLinearIsometry.comp q.J.axis).equivRange (rescale ρ (c i)))
      (π^2 * ρ⁻¹) n f) ∧
      Module.finrank ℝ (TangentSpace 𝓘(ℝ,E) (q.expo 0)) = (3+n)*3 := by
  have hf := R.intrinsic_flat h q e he
  haveI := (R.pair h (q.expo 0)).root_finite hf
  letI : Fintype ((R.pair h (q.expo 0)).Root (e.toLinearIsometry.comp q.J.axis).range) :=
    Fintype.ofFinite _
  obtain ⟨g⟩ := R.roots_agree h q e he
  refine ⟨((R.pair h _).B_axes hf q.simple g a hn rfl).short_basis,?_⟩
  rw [← e.toLinearEquiv.finrank_eq]
  apply Nat.cast_injective (R := ℝ)
  rw [a.three_dimension q.J]
  push_cast
  ring

end Reflections
end
end PolarHeat.Riemann
