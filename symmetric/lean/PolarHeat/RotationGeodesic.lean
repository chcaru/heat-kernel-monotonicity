/-
One-parameter subgroups are complete geodesics of exactly the Frobenius speed, with no normalization assumed a priori.
-/
import PolarHeat.RotationLieGroup
import PolarHeat.RotationSubgroups

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.RotationGroup
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance] euclidean
open NormedSpace MatrixFlow
variable {U V A B : Mat ι} {x y : SO ι} {u v : Alg ι}

open Riemann ChordAtlas

variable {X : Type} [MetricSpace X] [ChartedSpace (Alg ι) X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,Alg ι) x)]
    {a : X ≃ SO ι}

namespace Model
variable (m : Model a)
include m

lemma along (v : Alg ι) (s t : ℝ) :
    dist (a.symm (expo (s • v))) (a.symm (expo (t • v))) =
      dist (a.symm (expo ((0:ℝ) • v))) (a.symm (expo ((t-s) • v))) := by
  rw [← m.left_dist (expo (s • v))⁻¹,a.apply_symm_apply,a.apply_symm_apply,
    inv_mul_cancel,expo_left,zero_smul,exp_zero]

theorem geodesic (v : Alg ι) : Geodesic ‖v‖ (fun t : ℝ => a.symm (expo (t • v))) := by
  haveI := m.manifold
  haveI := m.distance
  haveI := m.tensor
  have hc : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,Alg ι) ∞ (fun t : ℝ => a.symm (expo (t • v))) :=
    m.smooth_exp.comp (contMDiff_iff_contDiff.mpr (contDiff_id.smul contDiff_const))
  refine homogeneous hc.continuous m.symmetric (m.along v) ?_ (norm_nonneg _) ?_
  · intro t
    obtain ⟨s,hx,hy⟩ := m.at_point (a.symm (expo (t • v)))
    refine ⟨s,hx,a.injective ?_⟩
    simp only [hy,a.apply_symm_apply,zero_smul,exp_zero,inv_one,mul_one,expo_twice]
  have hd : HasDerivAt (read a ∘ fun t : ℝ => a.symm (expo (t • v))) v.val 0 := by
    simp only [Function.comp_def,read_inv,exp_val]
    exact MatrixFlow.init v.val
  exact ray_limit m.toInduced hc hd

end Model

end
end PolarHeat.RotationGroup
