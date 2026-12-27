/-
The differential of the inclusion is isometric at each center in
orthonormal exponential coordinates. This gives positive definiteness
and the boundedness condition on the true tangent spaces.
-/
import MetricHeat.Group
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

open Finset Filter Matrix
open scoped Topology Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.MetricHeat
noncomputable section
open Turns Geometric

variable {n : ℕ}

open Bundle Bornology
open scoped Manifold
variable {d : ℕ} {B : Fin d → Mat n}

def dotL (n : ℕ) : Mat n →L[ℝ] Mat n →L[ℝ] ℝ :=
  let L := Complex.reCLM.comp (traceLinearMap (Fin n) ℝ ℂ).toContinuousLinearMap
  ((ContinuousLinearMap.compL ℝ (Mat n) (Mat n) ℝ L).comp
    (ContinuousLinearMap.mul ℝ (Mat n))).comp (starL' ℝ).toContinuousLinearMap

theorem dotL_apply (X Y : Mat n) : dotL n X Y = dot X Y := rfl

set_option backward.isDefEq.respectTransparency false in
theorem Axes.push (h : Axes B) (g : SU n) :
    letI := h.atlasData
    (mfderiv 𝓘(ℝ,Params d) 𝓘(ℝ,Mat n) (fun y : SU n => y.val) g :
      Params d →L[ℝ] Mat n) = fderiv ℝ (fun y => (h.patch g y).val) 0 := by
  letI := h.atlasData
  rw [mfderiv,if_pos (h.inclusion.mdifferentiable (by simp) g),
    modelWithCornersSelf_coe,Set.range_id,fderivWithin_univ]
  change fderiv ℝ (fun y => (h.patch g y).val) (localCoord B g g.val) = _
  rw [localCoord_center]

set_option backward.isDefEq.respectTransparency false in
theorem Axes.push_norm (h : Axes B) (g : SU n) (v : Params d) :
    letI := h.atlasData
    speedSq (mfderiv 𝓘(ℝ,Params d) 𝓘(ℝ,Mat n) (fun y : SU n => y.val) g v) =
      ∑ i, (v i)^2 := by
  letI := h.atlasData
  have he := h.velocity_norm g 0 v
  rw [h.metric_center,one_mulVec,dotProduct] at he
  rw [h.push]
  simp only [pow_two]
  exact he.symm

theorem sum_squares_pos {v : Params d} (hv : v ≠ 0) :
    0 < ∑ i, (v i)^2 := by
  have ⟨i,hi⟩ := Function.ne_iff.mp hv
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero hi⟩

theorem bounded_squares (d : ℕ) :
    IsVonNBounded ℝ {v : Params d | ∑ i, (v i)^2 < 1} := by
  refine (NormedSpace.isVonNBounded_ball ℝ (Params d) 1).subset ?_
  intro v hv
  rw [Metric.mem_ball,dist_zero_right,pi_norm_lt_iff (by norm_num : (0:ℝ) < 1)]
  intro i
  rw [Real.norm_eq_abs]
  have ht : (v i)^2 < 1 :=
    lt_of_le_of_lt (single_le_sum (f := fun j => (v j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)) hv
  rw [abs_lt]
  constructor <;> nlinarith

end
end HeatKernel.FirstFoot.MetricHeat
