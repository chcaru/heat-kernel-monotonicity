/-
Normalization of the rotation charts for the ordinary Frobenius inner product.
-/
import PolarHeat.RotationAtlas

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.RotationGroup
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance] euclidean
open NormedSpace MatrixFlow
variable {U V A B : Mat ι} {x y : SO ι} {u v : Alg ι}

namespace PatchData
variable (d : PatchData ι)

open Riemann ChordAtlas

scoped instance (priority := 2300) soTopology {ι : Type} [Fintype ι] [DecidableEq ι] :
    TopologicalSpace (SO ι) :=
  (inferInstance : MetricSpace (SO ι)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

abbrev atlas (d : PatchData ι) : ChartedSpace (Alg ι) (SO ι) := d.charts

lemma regular : letI := d.atlas
    IsManifold 𝓘(ℝ,Alg ι) ∞ (SO ι) := d.manifold

lemma tangent_expo (x : SO ι) (v : Alg ι) :
    fderiv ℝ (fun w : Alg ι => x.val * exp w.val) 0 v = x.val * v.val := by
  have he : HasFDerivAt NormedSpace.exp (1 : Mat ι →L[ℝ] Mat ι) ((skew ι).subtypeL 0) := by
    rw [map_zero]
    exact hasFDerivAt_exp_zero
  have ha := (he.comp 0 (skew ι).subtypeL.hasFDerivAt).const_mul x.val
  rw [show fderiv ℝ (fun w : Alg ι => x.val * exp w.val) 0 = _ from ha.fderiv]
  rfl

abbrev includeSO : SO ι → Mat ι := Subtype.val

def normalized (d : PatchData ι) : letI := d.atlas
    Normalized (Alg ι) (includeSO (ι := ι)) := by
  letI := d.atlas
  refine { chord := fun _ _ => rfl
           c := fun x w => x.val * exp w.val
           smooth := ambient
           chart := fun _ => Eventually.of_forall fun _ => rfl
           center := ?_ }
  intro x v w
  change ⟪fderiv ℝ (fun u : Alg ι => x.val * exp u.val) (d.patch x x) v,
    fderiv ℝ (fun u : Alg ι => x.val * exp u.val) (d.patch x x) w⟫ = _
  rw [d.zero_at,tangent_expo,tangent_expo,mul_left_dot]
  rfl

end PatchData

end
end PolarHeat.RotationGroup
