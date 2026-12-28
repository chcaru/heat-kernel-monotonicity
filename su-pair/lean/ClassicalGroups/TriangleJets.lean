/-
Equality of the translated and exponential-coordinate Hessians at the stationary points of SU(3).
-/
import ClassicalGroups.TriangleGradient

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Triangle
noncomputable section

open Turns Wronskians Weyl SmallRanks Geometric
open Transitions (space space_smooth space_ray second second_line scalar_hessian)
open HeatKernel.ClassicalGroups.Matching

variable {t x y s : ℝ} {P Q : SU 3} {X Y Z : Mat 3}
open scoped MatrixHeat


theorem grad2_trace (P : SU 3) (X Y : alg) :
    grad2 realTrace P X Y = (P.val * X.val * Y.val).trace.re := by
  rw [grad2,grad1,embedded.mixed_formula realTrace.contDiff]
  have h : fderiv ℝ realTrace = fun _ => realTrace := funext fun _ => realTrace.fderiv
  rw [h,(hasFDerivAt_const (𝕜 := ℝ) realTrace P.val).fderiv]
  exact add_zero _

theorem grad1_zero (ht : 0 < t) (hc : stationary t P) :
    grad1 (K t) P.val = 0 :=
  ContinuousLinearMap.ext fun X => (grad1_heat ht P X).trans (hc X.val X.property)

theorem grad2_heat (ht : 0 < t) (hc : stationary t P) (X Y : alg) :
    grad2 (K t) P X Y = H t P X.val Y.val := by
  have hh (Z : alg) : grad2 (K t) P Z Z = H t P Z.val Z.val :=
    (embedded.diagonal (K_smooth ht) P.val Z).trans (second_line (space_smooth _ ht _) Z.val)
  have he : grad2 (K t) P Y X = grad2 (K t) P X Y :=
    embedded.mixed_symm (K_smooth ht) (grad1_zero ht hc) Y X (commutator Y X)
  have ha := hh (X+Y)
  change grad2 (K t) P (X+Y) (X+Y) = H t P (X.val + Y.val) (X.val + Y.val) at ha
  simp only [map_add,_root_.add_apply,hh,he,H_sym ht P Y.val X.val] at ha
  linarith

theorem grad2_at (ht : 0 < t) (hc : stationary t P) (s : ℝ) (X Y : alg) :
    grad2 (W t s) P X Y = (1-s) * (P.val * X.val * Y.val).trace.re +
      s * H t P X.val Y.val := by
  rw [grad2_mix ht,grad2_trace,grad2_heat ht hc]
end
end HeatKernel.FirstFoot.Triangle
