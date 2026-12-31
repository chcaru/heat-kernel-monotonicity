/-
Identify every orbit tangent by the moving exponential and its isometric derivative.
-/
import PolarHeat.TwistedMetricDifferential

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

variable {X : Type} [MetricSpace X] [ChartedSpace S X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,S) x)]
    {a : X ≃ r.Space}

namespace Model
variable (m : Model r a)
include m

def atBase (r : Twist S) (a : X ≃ r.Space) (x : X) (u : S) := a.symm (act (choose (a x)) (travel r u))

omit m [MetricSpace X] [ChartedSpace S X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,S) x)] in
lemma atBase_zero (x : X) : atBase r a x 0 = x := by
  have h : travel r 0 = r.origin := Subtype.ext (Subtype.ext NormedSpace.exp_zero)
  rw [atBase,h,show act (choose (a x)) r.origin = a x from reaches_at _,a.symm_apply_apply]

omit m [MetricSpace X] [ChartedSpace S X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,S) x)] in
lemma atBase_read (x : X) (u : S) :
    read a (atBase r a x u) = r.slide (choose (a x)) (exp u.val) := by
  simp only [atBase,read,a.apply_symm_apply];rfl

lemma atBase_smooth (x : X) : ContMDiff 𝓘(ℝ,S) 𝓘(ℝ,S) ∞ (atBase r a x) := by
  apply m.recover
  simp only [Function.comp_def,atBase_read]
  exact contMDiff_iff_contDiff.mpr (PatchData.ambient (a x))

lemma d_atBase (x : X) (u : S) :
    mfderiv 𝓘(ℝ,S) 𝓘(ℝ,Mat ι) (read a) (atBase r a x 0)
      (mfderiv 𝓘(ℝ,S) 𝓘(ℝ,S) (atBase r a x) 0 u) = r.slide (choose (a x)) u.val := by
  have h := mfderiv_comp (0:S) ((m.smooth _).mdifferentiableAt (by simp))
    ((m.atBase_smooth x _).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h
  have ht := (DFunLike.congr_fun h u).symm
  simp only [Function.comp_def,atBase_read] at ht
  exact ht.trans (PatchData.tangent_travel (choose (a x)) u)

lemma atBase_initial (x : X) :
    ∃ A : S ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,S) (atBase r a x 0),
      ∀ u, mfderiv 𝓘(ℝ,S) 𝓘(ℝ,S) (atBase r a x) 0 u = A u := by
  apply initial_isometry
  intro u
  rw [← m.norm,m.d_atBase,slide,mul_right_norm,mul_left_norm]
  rfl

end Model

end Twist

end
end PolarHeat.RotationGroup
