/-
The subgroup logarithm has normalized speeds for the Frobenius tensor.
-/
import PolarHeat.SubrotationAtlas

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

namespace PatchData
variable (d : PatchData r)

open Riemann ChordAtlas

scoped instance (priority := 2300) soTopology (K : Subgroup (SO ι)) :
    TopologicalSpace K :=
  (inferInstance : MetricSpace K).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

abbrev atlas (d : PatchData r) : ChartedSpace S K := d.charts

lemma regular : letI := d.atlas
    IsManifold 𝓘(ℝ,S) ∞ K := d.manifold

lemma tangent_expo (x : K) (v : S) :
    fderiv ℝ (fun w : S => x.val.val * exp w.val) 0 v = x.val.val * v.val := by
  have he : HasFDerivAt NormedSpace.exp (1 : Mat ι →L[ℝ] Mat ι) (S.subtypeL 0) := by
    rw [map_zero]
    exact hasFDerivAt_exp_zero
  have ha := (he.comp 0 S.subtypeL.hasFDerivAt).const_mul x.val.val
  rw [show fderiv ℝ (fun w : S => x.val.val * exp w.val) 0 = _ from ha.fderiv]
  rfl

def normalized (d : PatchData r) : letI := d.atlas
    Normalized S (raw (K := K)) := by
  letI := d.atlas
  refine { chord := fun _ _ => rfl
           c := fun x w => x.val.val * exp w.val
           smooth := ambient
           chart := fun _ => Eventually.of_forall fun _ => rfl
           center := ?_ }
  intro x v w
  change ⟪fderiv ℝ (fun u : S => x.val.val * exp u.val) (d.patch x x) v,
    fderiv ℝ (fun u : S => x.val.val * exp u.val) (d.patch x x) w⟫ = _
  rw [d.zero_at,tangent_expo,tangent_expo,mul_left_dot]
  rfl

end PatchData

end Subrotation

end
end PolarHeat.RotationGroup
