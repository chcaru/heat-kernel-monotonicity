/-
The compact subgroup is a Lie group with bi-invariant metric.
-/
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import PolarHeat.SubrotationBiInvariant

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.RotationGroup
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance] euclidean
open NormedSpace MatrixFlow
variable {U V A B : Mat ι} {x y : SO ι} {u v : Alg ι}

variable {S : Submodule ℝ (Mat ι)} {C D : Mat ι}

attribute [local instance] rotations_topological
variable {K : Subgroup (SO ι)}

namespace Subrotation
variable {r : Realizes S K}

open Riemann ChordAtlas

variable {X : Type} [MetricSpace X] [ChartedSpace S X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,S) x)]
    {a : X ≃ K}

namespace Model
variable (m : Model r a)
include m

local notation "I" => 𝓘(ℝ,S)
local notation "J" => 𝓘(ℝ,Mat ι)

lemma mul_smooth : ContMDiff ((I).prod I) I ∞ (fun p : X × X => a.symm (a p.1 * a p.2)) := by
  apply m.recover
  let C := ContinuousLinearMap.mul ℝ (Mat ι)
  have hc : ContMDiff J 𝓘(ℝ,Mat ι →L[ℝ] Mat ι) ∞ C := contMDiff_iff_contDiff.mpr C.contDiff
  simp only [Function.comp_def,read_inv]
  exact ((hc.comp m.smooth).comp contMDiff_fst).clm_apply (m.smooth.comp contMDiff_snd)

lemma inv_smooth : ContMDiff I I ∞ (fun x : X => a.symm (a x)⁻¹) := by
  apply m.motion transposition
  intro x
  rw [read_inv]; change ((a x).val⁻¹).val = _;rw [inv_val];rfl

theorem lie : letI := a.group
    LieGroup I ∞ X ∧
      (∀ x : X, Isometry (fun y => x * y)) ∧ ∀ x : X, Isometry (fun y => y * x) := by
  haveI := m.manifold
  letI := a.group
  haveI : ContMDiffMul I ∞ X := { contMDiff_mul := m.mul_smooth }
  exact ⟨⟨m.inv_smooth⟩,fun x => Isometry.of_dist_eq (m.left_dist (a x)),
    fun x => Isometry.of_dist_eq (m.right_dist (a x))⟩

end Model

end Subrotation

end
end PolarHeat.RotationGroup
