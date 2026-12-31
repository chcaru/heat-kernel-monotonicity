/-
Every pair of nontrivial hyperplane reflections gives a rotation, varying continuously with the nonzero normals.
-/
import PolarHeat.OrthogonalCoordinates

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.RotationGroup
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance] euclidean
open NormedSpace MatrixFlow
variable {U V A B : Mat ι} {x y : SO ι} {u v : Alg ι}

open Submodule

abbrev mirror (v : Vec ι) : Rigid ι := (ℝ ∙ v)ᗮ.reflection

omit [DecidableEq ι] in
lemma mirror_zero : mirror (0 : Vec ι) = 1 := by
  ext w
  rw [mirror,reflection_orthogonal_apply,reflection_singleton_apply]
  simp

lemma mirror_det {v : Vec ι} (hv : v ≠ 0) : (matrix (mirror v)).det = -1 := by
  rw [matrix,LinearMap.det_toMatrix]
  change LinearMap.det ((ℝ ∙ v)ᗮ.reflection.toLinearEquiv : Vec ι →ₗ[ℝ] Vec ι) = _
  rw [det_reflection,orthogonal_orthogonal,finrank_span_singleton hv,pow_one]

abbrev Normal (ι : Type) := {v : Vec ι // v ≠ 0}

omit [DecidableEq ι] in
lemma mirror_apply_cont (w : Vec ι) : Continuous (fun v : Normal ι => mirror v.val w) := by
  simp only [mirror,reflection_orthogonal_apply,reflection_singleton_apply]
  have hc : Continuous (fun v : Normal ι => v.val) := continuous_subtype_val
  have hn (v : Normal ι) : ‖v.val‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr v.property)
  have hm : Continuous (fun v : Normal ι => (⟪v.val,w⟫ / ‖v.val‖^2) • v.val) :=
    ((hc.inner (𝕜 := ℝ) continuous_const).div (hc.norm.pow 2) hn).smul hc
  exact ((hm.nsmul 2).sub continuous_const).neg

lemma mirror_cont : Continuous (fun v : Normal ι => matrix (mirror v.val)) := by
  apply continuous_matrix
  intro i j
  simp only [entry]
  exact (PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).comp (mirror_apply_cont _)

def pair (v w : Normal ι) : SO ι :=
  ⟨matrix (mirror v.val * mirror w.val), mem_specialOrthogonalGroup_iff.mpr
    ⟨mat_orth _,by rw [mat_mul,det_mul,mirror_det v.2,mirror_det w.2,neg_mul_neg,one_mul]⟩⟩

lemma pair_cont (w : Normal ι) : Continuous (fun v => pair v w) := by
  apply Continuous.subtype_mk
  simp only [mat_mul]
  exact mirror_cont.mul continuous_const

end
end PolarHeat.RotationGroup
