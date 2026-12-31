/-
The remaining B3 case has a twenty-one dimensional tangent space and three short planes.
-/
import PolarHeat.IntrinsicShortBasis
import PolarHeat.DoubleBMatch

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

theorem double_basis (a : Family ρ 2 0 2 c Q) :
    (R.pair h (q.expo 0)).DoubleAxes
      (fun i => π • (e.toLinearIsometry.comp q.J.axis).equivRange (rescale ρ (c i)))
      (π^2 * ρ⁻¹) ∧
      Module.finrank ℝ (TangentSpace 𝓘(ℝ,E) (q.expo 0)) = 21 := by
  have hf := R.intrinsic_flat h q e he
  haveI := (R.pair h (q.expo 0)).root_finite hf
  letI : Fintype ((R.pair h (q.expo 0)).Root (e.toLinearIsometry.comp q.J.axis).range) :=
    Fintype.ofFinite _
  obtain ⟨g⟩ := R.roots_agree h q e he
  refine ⟨(R.pair h _).B_double hf q.simple g a,?_⟩
  rw [← e.toLinearEquiv.finrank_eq]
  apply Nat.cast_injective (R := ℝ)
  rw [a.three_dimension q.J]
  norm_num

end Reflections
end
end PolarHeat.Riemann
