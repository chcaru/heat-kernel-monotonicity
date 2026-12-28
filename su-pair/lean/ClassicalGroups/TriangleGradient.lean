/-
Differentials of the trace, the heat kernel and the convex deformation on SU(3).
-/
import ClassicalGroups.TriangleData

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Triangle
noncomputable section

open Turns Wronskians Weyl SmallRanks Geometric
open Transitions (space space_smooth space_ray second second_line scalar_hessian)
open HeatKernel.ClassicalGroups.Matching

variable {t x y s : ℝ} {P Q : SU 3} {X Y Z : Mat 3}
open scoped MatrixHeat


def W (t s : ℝ) := Scene.mix realTrace (K t) s

theorem W_smooth (ht : 0 < t) (s : ℝ) : ContDiff ℝ ∞ (W t s) :=
  (contDiff_const.mul realTrace.contDiff).add (contDiff_const.mul (K_smooth ht))

abbrev grad1 (F : Mat 3 → ℝ) := embedded.scene.diff F

theorem grad1_trace (M : Mat 3) (X : alg) : grad1 realTrace M X = (M * X.val).trace.re := by
  rw [grad1,embedded.diff_formula realTrace.contDiff,realTrace.fderiv]
  rfl

theorem grad1_heat (ht : 0 < t) (P : SU 3) (X : alg) :
    grad1 (K t) P.val X = fderiv ℝ (space (by decide) t P) 0 X.val :=
  (embedded.directional (K_smooth ht) P.val X).unique (Transitions.line_zero (space_smooth _ ht P) _)

theorem grad1_mix (ht : 0 < t) (s : ℝ) (M : Mat 3) (X : alg) :
    grad1 (W t s) M X =
      (1-s) * grad1 realTrace M X + s * grad1 (K t) M X := by
  have h := ((embedded.directional realTrace.contDiff M X).const_mul (1-s)).fun_add
    ((embedded.directional (K_smooth ht) M X).const_mul s)
  exact (embedded.directional (W_smooth ht s) M X).unique h

abbrev grad2 (F : Mat 3 → ℝ) (P : SU 3) := embedded.scene.diff (grad1 F) P.val

theorem grad2_mix (ht : 0 < t) (s : ℝ) (P : SU 3) (X Y : alg) :
    grad2 (W t s) P X Y =
      (1-s) * grad2 realTrace P X Y + s * grad2 (K t) P X Y := by
  have h {F : Mat 3 → ℝ} (hF : ContDiff ℝ ∞ F) : HasDerivAt
      (fun r : ℝ => grad1 F (P.val * NormedSpace.exp (r • X.val)) Y) (grad2 F P X Y) 0 := by
    rw [grad2,grad1,← embedded.mixed hF]
    exact embedded.directional ((embedded.scene.smooth_diff hF).clm_apply contDiff_const) P.val X
  have hh := h (W_smooth ht s)
  simp_rw [grad1_mix ht] at hh
  exact hh.unique (((h realTrace.contDiff).const_mul (1-s)).fun_add
    ((h (K_smooth ht)).const_mul s))
end
end HeatKernel.FirstFoot.Triangle
