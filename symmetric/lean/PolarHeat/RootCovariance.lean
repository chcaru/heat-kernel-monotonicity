/-
The weighted second moment of the roots is self-adjoint and invariant under every multiplicity-preserving isometry.
-/
import PolarHeat.CurvatureSupport
import PolarHeat.SignedCorootsSet

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Deck
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L H Q : Submodule ℤ V} {i j k : ι} {x y z : V}

namespace Curved

lemma covariance (R : ι → Factor V) (x y : V) :
    ⟪curvature R x,y⟫ = mass R (fun a => ⟪a,x⟫ * ⟪a,y⟫) := by
  simp only [curvature,sum_inner,real_inner_smul_left,mass,mul_assoc]

lemma symmetric (R : ι → Factor V) (x y : V) :
    ⟪curvature R x,y⟫ = ⟪curvature R y,x⟫ := by
  rw [covariance,covariance]
  simp only [mul_comm]

lemma invariant {T : V ≃ₗᵢ[ℝ] V} (h : InvariantMass R T) (x y : V) :
    ⟪curvature R (T x),T y⟫ = ⟪curvature R x,y⟫ := by
  let f := fun a => ⟪a,T x⟫ * ⟪a,T y⟫
  have he : Function.Even f := by
    intro a
    simp only [f,inner_neg_left,neg_mul_neg]
  rw [covariance,covariance,←h f he]
  simp only [f,Function.comp_def,T.inner_map_map]

end Curved
end
end PolarHeat.Deck
