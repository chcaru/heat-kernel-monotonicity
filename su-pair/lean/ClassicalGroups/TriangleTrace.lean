/-
The real trace in the two-angle coordinates, and vanishing at all stationary points.
-/
import ClassicalGroups.TriangleJets

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Triangle
noncomputable section

open Turns Wronskians Weyl SmallRanks Geometric
open Transitions (space space_smooth space_ray second second_line scalar_hessian)
open HeatKernel.ClassicalGroups.Matching

variable {t x y s : ℝ} {P Q : SU 3} {X Y Z : Mat 3}
open scoped MatrixHeat


theorem re_triple (x y : ℝ) :
    realTrace (triple_reduction.group x y).val = trace x y := by
  have h := triple_trace x y
  rw [bump_value] at h
  change (triple_reduction.group x y).val.trace.re = _
  unfold trace
  norm_num at h
  linarith

theorem intertwine {U : unitary (Mat 3)} (h : X * U.val = U.val * Y) :
    X.trace = Y.trace := by
  rw [← trace_conj U Y,← h,mul_assoc,U.property.2,mul_one]

theorem orbit.realTrace_eq (h : orbit P Q) : realTrace P.val = realTrace Q.val := by
  obtain ⟨U,hu⟩ := h
  exact congrArg Complex.re (intertwine hu)

theorem star_of_square (h : P*P = 1) : star P.val = P.val := by
  have hh : P⁻¹ = P := inv_eq_of_mul_eq_one_left h
  exact congrArg Subtype.val hh

theorem trace_fixed (ht : 0 < t) (hc : stationary t P) (X : alg) :
    grad1 realTrace P.val X = 0 := by
  have hx : Tangent X.val := X.property
  rw [grad1_trace]
  have hz (j : ℤ) : ((center j).val * X.val).trace = 0 := by
    rw [center,Transitions.scalar_eq,smul_mul_assoc,one_mul,Matrix.trace_smul,hx.2,smul_zero]
  rcases (loci ht P).mp hc with h | rfl | rfl
  · have he : star (P.val * X.val).trace = -(P.val * X.val).trace := by
      rw [← Matrix.trace_conjTranspose,← Matrix.star_eq_conjTranspose,star_mul,
        hx.1,star_of_square h,neg_mul,Matrix.trace_neg,Matrix.trace_mul_comm]
    have ha := congrArg Complex.re he
    simp at ha
    linarith
  · rw [hz]; rfl
  · rw [hz]; rfl

theorem grad1_transfer (ht : 0 < t) (h : orbit P Q) (hs : grad1 (W t s) P.val = 0) :
    grad1 (W t s) Q.val = 0 := by
  obtain ⟨U,hu⟩ := h
  ext X
  let Y : alg := ⟨ad U X.val,tangent_conj _ X.property⟩
  have e : P.val * Y.val * U.val = U.val * (Q.val * X.val) := by
    dsimp [Y]
    rw [mul_assoc,from_ad,← mul_assoc,hu,mul_assoc]
  have hv : grad1 (K t) P.val Y = grad1 (K t) Q.val X := by
    rw [grad1_heat ht,grad1_heat ht]
    have hP := Transitions.line_zero (space_smooth (by decide) ht P) (U.val * X.val * star U.val)
    simp_rw [space_transfer U hu] at hP
    exact hP.unique (Transitions.line_zero (space_smooth (by decide) ht Q) X.val)
  have hz := DFunLike.congr_fun hs Y
  rw [grad1_mix ht,grad1_trace,intertwine e,hv] at hz
  rw [grad1_mix ht,grad1_trace]
  exact hz
end
end HeatKernel.FirstFoot.Triangle
