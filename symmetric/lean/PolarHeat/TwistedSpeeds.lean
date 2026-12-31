/-
Frobenius speeds agree with the tensor in the moving chart.
-/
import PolarHeat.TwistedAtlas
import PolarHeat.EmbeddedSpeeds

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
namespace Twist
variable {r : Twist S}

open Riemann ChordAtlas

scoped instance (priority := 2300) algTopology (S : Submodule ℝ (Mat ι)) :
    TopologicalSpace S :=
  NormedAddCommGroup.toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

scoped instance (priority := 2300) orbitTopology (r : Twist S) :
    TopologicalSpace r.Space :=
  (inferInstance : MetricSpace r.Space).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

namespace PatchData
variable (d : PatchData r)

abbrev atlas (d : PatchData r) : ChartedSpace S r.Space := d.charts

lemma regular : letI := d.atlas
    IsManifold 𝓘(ℝ,S) ∞ r.Space := d.manifold

lemma tangent_travel (g : SO ι) (v : S) :
    fderiv ℝ (fun w : S => r.slide g (exp w.val)) 0 v = r.slide g v.val := by
  have he : HasFDerivAt NormedSpace.exp (1 : Mat ι →L[ℝ] Mat ι) (S.subtypeL 0) := by
    rw [map_zero]
    exact hasFDerivAt_exp_zero
  have ha := ((he.comp 0 S.subtypeL.hasFDerivAt).const_mul g.val).mul_const' ((r.σ g)⁻¹).val
  rw [show fderiv ℝ (fun w : S => r.slide g (exp w.val)) 0 = _ from ha.fderiv]
  rfl

def normalized (d : PatchData r) : letI := d.atlas
    Normalized S (raw (r := r)) := by
  letI := d.atlas
  refine { chord := fun _ _ => rfl
           c := fun x w => r.slide (choose x) (exp w.val)
           smooth := ambient
           chart := fun _ => Eventually.of_forall fun _ => rfl
           center := ?_ }
  intro x v w
  change ⟪fderiv ℝ (fun u : S => r.slide (choose x) (exp u.val)) (d.patch x x) v,
    fderiv ℝ (fun u : S => r.slide (choose x) (exp u.val)) (d.patch x x) w⟫ = _
  rw [d.zero_at,tangent_travel,tangent_travel,r.slide_inner]
  rfl

end PatchData

end Twist

end
end PolarHeat.RotationGroup
