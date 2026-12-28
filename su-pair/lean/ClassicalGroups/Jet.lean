/-
First and second straight-line jets used to classify central critical points.
-/
import ClassicalGroups.ScalarCenter

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Transitions
noncomputable section

open Wronskians


variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → ℝ}

def second (f : V → ℝ) (x : V) := fderiv ℝ (fderiv ℝ f) x

theorem d_line (hf : Differentiable ℝ f) (x v : V) (s : ℝ) :
    HasDerivAt (fun r : ℝ => f (x + r • v)) (fderiv ℝ f (x + s • v) v) s := by
  have h := (hasDerivAt_id' s).smul_const v
  rw [one_smul] at h
  exact (hf _).hasFDerivAt.comp_hasDerivAt s (h.const_add x)

theorem d_field (hf : ContDiff ℝ 2 f) (x v w : V) (s : ℝ) :
    HasDerivAt (fun r : ℝ => fderiv ℝ f (x + r • v) w) (second f (x + s • v) v w) s := by
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have h := (hasDerivAt_id' s).smul_const v
  rw [one_smul] at h
  have hh := (hd _).hasFDerivAt.comp_hasDerivAt s (h.const_add x)
  exact (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp_hasDerivAt s hh

theorem line_zero (hf : ContDiff ℝ 2 f) (v : V) :
    HasDerivAt (fun r : ℝ => f (r • v)) (fderiv ℝ f 0 v) 0 := by
  simpa only [zero_add,zero_smul] using d_line (hf.differentiable (by norm_num)) 0 v 0

theorem second_line (hf : ContDiff ℝ 2 f) (v : V) :
    iteratedDeriv 2 (fun r : ℝ => f (r • v)) 0 = second f 0 v v := by
  have he : deriv (fun r : ℝ => f (r • v)) = fun s : ℝ => fderiv ℝ f (s • v) v := by
    funext s
    simpa only [zero_add] using (d_line (hf.differentiable (by norm_num)) 0 v s).deriv
  rw [iteratedDeriv_succ,iteratedDeriv_one,he]
  simpa only [zero_add,zero_smul] using (d_field hf 0 v v 0).deriv
end
end HeatKernel.FirstFoot.Transitions
