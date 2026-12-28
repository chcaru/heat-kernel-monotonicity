/-
Symmetry of the differentiated right gradient at a stationary point and its values on exponential rays.
-/
import ClassicalGroups.MatrixSlopes
import MetricHeat.Extension
import ClassicalGroups.TriangleBott

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.ClassicalGroups.Matching
noncomputable section

open Set


variable {G : Type} [Group G] [TopologicalSpace G]
  {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {L : Submodule ℝ A}

open FirstFoot.MetricHeat

namespace MatrixData

variable (D : MatrixData G L)

variable [IsTopologicalGroup G] [CompactSpace G] {F : A → ℝ}

theorem diff_formula (hf : ContDiff ℝ ∞ F) (P : A) (X : L) :
    D.scene.diff F P X = fderiv ℝ F P (P * (X:A)) := by
  have h := (hasDerivAt_exp_smul_const (X:A) (0:ℝ)).const_mul P
  simp only [zero_smul,NormedSpace.exp_zero,one_mul] at h
  have e := ((hf.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt 0 h
  simpa only [zero_smul,NormedSpace.exp_zero,mul_one] using (D.directional hf P X).unique e

theorem mixed_formula (hf : ContDiff ℝ ∞ F) (P : A) (X Y : L) :
    D.scene.diff (D.scene.diff F) P X Y =
      fderiv ℝ F P (P * X.val * Y.val) +
      fderiv ℝ (fderiv ℝ F) P (P * X.val) (P * Y.val) := by
  let B := (ContinuousLinearMap.mul ℝ A).flip Y.val
  have h := ((((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) P).hasFDerivAt.clm_apply
    B.hasFDerivAt).fderiv
  rw [← D.mixed hf,D.diff_formula ((D.scene.smooth_diff hf).clm_apply contDiff_const)]
  have he : (fun Q => D.scene.diff F Q Y) = fun Q => fderiv ℝ F Q (B Q) :=
    funext fun Q => D.diff_formula hf Q _
  rw [he,h]
  rfl

theorem mixed_symm (hf : ContDiff ℝ ∞ F) {P : A} (hc : D.scene.diff F P = 0)
    (X Y : L) (h : X.val * Y.val - Y.val * X.val ∈ L) :
    D.scene.diff (D.scene.diff F) P X Y = D.scene.diff (D.scene.diff F) P Y X := by
  have hh := D.diff_formula hf P ⟨_,h⟩
  rw [hc] at hh
  change 0 = fderiv ℝ F P (P * (X.val * Y.val - Y.val * X.val)) at hh
  rw [mul_sub,← mul_assoc,← mul_assoc,map_sub] at hh
  rw [D.mixed_formula hf,D.mixed_formula hf,sub_eq_zero.mp hh.symm]
  exact congrArg (_ + ·) (hf.contDiffAt.isSymmSndFDerivAt (by simpa using FirstFoot.MetricHeat.two_le_smooth) |>.eq _ _)

theorem diagonal (hf : ContDiff ℝ ∞ F) (P : A) (X : L) :
    D.scene.diff (D.scene.diff F) P X X =
      iteratedDeriv 2 (fun t : ℝ => F (P * NormedSpace.exp (t • X.val))) 0 := by
  have he (r : ℝ) : deriv (fun t : ℝ => F (P * NormedSpace.exp (t • X.val))) r =
      D.scene.diff F (P * NormedSpace.exp (r • X.val)) X := by
    rw [D.diff_formula hf,mul_assoc]
    exact (((hf.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_exp_smul_const X.val r).const_mul P)).deriv
  rw [iteratedDeriv_succ,iteratedDeriv_one,← D.mixed hf]
  rw [show deriv (fun t : ℝ => F (P * NormedSpace.exp (t • X.val))) =
    fun r => D.scene.diff F (P * NormedSpace.exp (r • X.val)) X from funext he]
  exact (D.directional ((D.scene.smooth_diff hf).clm_apply contDiff_const) P X).deriv.symm

end MatrixData
end
end HeatKernel.ClassicalGroups.Matching
