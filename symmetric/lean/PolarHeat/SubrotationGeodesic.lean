/-
The one-parameter subgroups are complete geodesics of the specified speed.
-/
import PolarHeat.SubrotationLieGroup
import PolarHeat.SubrotationSubgroups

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

lemma along (v : S) (s t : ℝ) :
    dist (a.symm (expo r (s • v))) (a.symm (expo r (t • v))) =
      dist (a.symm (expo r ((0:ℝ) • v))) (a.symm (expo r ((t-s) • v))) := by
  rw [← m.left_dist (expo r (s • v))⁻¹,a.apply_symm_apply,a.apply_symm_apply,
    inv_mul_cancel,expo_left,zero_smul,expo_zero]

theorem geodesic (v : S) : Geodesic ‖v‖ (fun t : ℝ => a.symm (expo r (t • v))) := by
  haveI := m.manifold
  haveI := m.distance
  haveI := m.tensor
  have hc : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,S) ∞ (fun t : ℝ => a.symm (expo r (t • v))) :=
    m.smooth_exp.comp (contMDiff_iff_contDiff.mpr (contDiff_id.smul contDiff_const))
  refine homogeneous hc.continuous m.symmetric (m.along v) ?_ (norm_nonneg _) ?_
  · intro t
    obtain ⟨s,hx,hy⟩ := m.at_point (a.symm (expo r (t • v)))
    refine ⟨s,hx,a.injective ?_⟩
    simp only [hy,a.apply_symm_apply,zero_smul,expo_zero,inv_one,mul_one,expo_twice]
  have hd : HasDerivAt (read a ∘ fun t : ℝ => a.symm (expo r (t • v))) v.val 0 := by
    simp only [Function.comp_def,read_inv,exp_val]
    exact MatrixFlow.init v.val
  exact ray_limit m.toInduced hc hd

end Model

end Subrotation

end
end PolarHeat.RotationGroup
