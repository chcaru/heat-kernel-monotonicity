/-
Strict radial sign in the chamber for the linear interpolation with the trace.
-/
import ClassicalGroups.TriangleTrace

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Triangle
noncomputable section

open Turns Wronskians Weyl SmallRanks Geometric
open Transitions (space space_smooth space_ray second second_line scalar_hessian)
open HeatKernel.ClassicalGroups.Matching

variable {t x y s : ℝ} {P Q : SU 3} {X Y Z : Mat 3}
open scoped MatrixHeat


abbrev axis (x y : ℝ) : alg := ⟨generator (triple x y),
  show Tangent _ from ⟨skew _,traceless.mpr (triple_zero _ _)⟩⟩

theorem trace_radial (x y : ℝ) :
    HasDerivAt (fun r : ℝ => trace (r*x) (r*y))
      (-(x*g x |y| + |y| * k x |y|)) 1 := by
  have hx := (hasDerivAt_id' (1:ℝ)).mul_const x
  have hy := (hasDerivAt_id' (1:ℝ)).mul_const |y|
  have h := (((hx.cos.const_mul 2).fun_mul hy.cos).fun_add (hy.const_mul 2).cos)
  have he (s : ℝ) : trace (s*x) (s*y) = trace (s*x) (s*|y|) := by
    rcases le_total 0 y with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,mul_neg,trace,trace,cos_neg,mul_neg,cos_neg]
  simp_rw [he]
  apply h.congr_deriv
  simp only [one_mul,g,k,sin_two_mul]
  ring

theorem grad1_rayT (x y : ℝ) :
    grad1 realTrace (triple_reduction.group x y).val (axis x y) =
      -(x*g x |y| + |y| * k x |y|) := by
  have h (r : ℝ) : realTrace ((triple_reduction.group x y).val *
      NormedSpace.exp (r • (axis x y).val)) = trace ((1+r)*x) ((1+r)*y) := by
    change realTrace (point (triple x y) * NormedSpace.exp (r • generator (triple x y))) = _
    rw [← generator_smul,exponential,← triple_linear,← point_add,← triple_add,
      add_mul,add_mul,one_mul,one_mul]
    exact re_triple _ _
  have hd := embedded.directional realTrace.contDiff (triple_reduction.group x y).val (axis x y)
  simp_rw [h] at hd
  exact hd.unique ((trace_radial x y).comp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).const_add 1)
    (by simp) |>.congr_deriv (mul_one _))

theorem grad1_rayK (ht : 0 < t) (x y : ℝ) :
    grad1 (K t) (triple_reduction.group x y).val (axis x y) =
      x * dx heat t x |y| + |y| * dy heat t x |y| := by
  rw [grad1_heat ht]
  have hd := Transitions.line_zero (space_smooth (by decide) ht (triple_reduction.group x y))
    (generator (triple x y))
  simp_rw [on_line ht] at hd
  have hr := (radial ht x y).comp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).const_add 1) (by simp)
  simp only [Function.comp_def,add_mul,one_mul,mul_one] at hr
  exact hd.unique hr


theorem trace_negative (ht : 0 < t) (hc : cell true x y) (hv : ¬ vertex x y) :
    0 < x * g x y + y * k x y := by
  obtain ⟨C,hC,h⟩ := upper ht
  obtain ⟨h1,h2⟩ := h _ _ hc
  apply pos_of_mul_pos_right _ hC.le
  nlinarith [mul_le_mul_of_nonneg_left h1 (cell_x hc),
    mul_le_mul_of_nonneg_left h2 hc.1,radial_neg ht hc hv]

theorem blend_negative (ht : 0 < t) (hs : s ∈ Scene.segment) (hc : cell true x |y|)
    (hv : ¬vertex x |y|) :
    grad1 (W t s) (triple_reduction.group x y).val (axis x y) < 0 := by
  rw [grad1_mix ht,grad1_rayT,grad1_rayK ht]
  have h1 := neg_neg_of_pos (trace_negative ht hc hv)
  have h2 := radial_neg ht hc hv
  rcases hs.1.eq_or_lt with h|h
  · rwa [← h,sub_zero,one_mul,zero_mul,add_zero]
  exact add_neg_of_nonpos_of_neg
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs.2) h1.le)
    (mul_neg_of_pos_of_neg h h2)
end
end HeatKernel.FirstFoot.Triangle
