/-
An ambient analytic chart tangent to the identity whose tangential slice lies in the orbit.
-/
import ClassicalGroups.OrbitMotor

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions
open Geometric MatrixHeat

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}

variable {S T : Finset (Fin n)} {F : Family n} {x y : Vec n}

variable {b : Fin n} {X Y Z V W : Mat n} {U : unitary (Mat n)}


open MetricHeat

def motion (S : Finset (Fin n)) (r : ℝ) (Y : Mat n) : unitary (Mat n) := by
  refine ⟨NormedSpace.exp (motor S r Y),?_⟩
  have he := (Matrix.mem_specialUnitaryGroup_iff.mp ((motor_tangent S r Y).path 1)).1
  rwa [one_smul] at he

def reach (S : Finset (Fin n)) (r : ℝ) (Y : Mat n) :=
  ad (motion S r Y) (r • axis S + (Y - sweep S r Y))

theorem reach_expr (S : Finset (Fin n)) (r : ℝ) (Y : Mat n) :
    reach S r Y = NormedSpace.exp (motor S r Y) * (r • axis S + (Y - sweep S r Y)) *
      star (NormedSpace.exp (motor S r Y)) := rfl

@[simp] theorem reach_zero (S : Finset (Fin n)) (r : ℝ) : reach S r 0 = r • axis S := by
  simp [reach_expr,sweep]

theorem exp_ana (n : ℕ) : ContDiff ℝ ω (NormedSpace.exp : Mat n → Mat n) :=
  contDiff_iff_contDiffAt.mpr fun X => (NormedSpace.exp_analytic (𝕂 := ℝ) X).contDiffAt

theorem reach_ana (S : Finset (Fin n)) (r : ℝ) : ContDiff ℝ ω (reach S r) := by
  have h : ContDiff ℝ ω (motor S r) := (motor S r).toContinuousLinearMap.contDiff
  have he : ContDiff ℝ ω (fun Y => NormedSpace.exp (motor S r Y)) := (exp_ana n).comp h
  have hs : ContDiff ℝ ω (sweep S r) := (h.mul contDiff_const).sub (contDiff_const.mul h)
  exact (he.mul (contDiff_const.add (contDiff_id.sub hs))).mul ((starL' ℝ).contDiff.comp he)

theorem motion_line (S : Finset (Fin n)) (r : ℝ) (Y : Mat n) :
    HasDerivAt (fun x : ℝ => NormedSpace.exp (motor S r (x • Y))) (motor S r Y) 0 := by
  have he := (hasDerivAt_id' (0:ℝ)).smul_const (motor S r Y)
  rw [one_smul] at he
  simp_rw [map_smul]
  exact (exp_strict (A := Mat n)).hasFDerivAt.comp_hasDerivAt_of_eq 0 he (zero_smul _ _).symm

theorem reach_line (S : Finset (Fin n)) (r : ℝ) (Y : Mat n) :
    HasDerivAt (fun x : ℝ => reach S r (x • Y)) Y 0 := by
  have hd := motion_line S r Y
  have he : HasDerivAt (fun x : ℝ => r • axis S + (x • Y - sweep S r (x • Y)))
      (Y - sweep S r Y) 0 := by
    have hi := ((hasDerivAt_id' (0:ℝ)).smul_const (Y - sweep S r Y)).const_add (r • axis S)
    have hs (x : ℝ) : sweep S r (x • Y) = x • sweep S r Y := by
      rw [sweep,map_smul,smul_mul_assoc,mul_smul_comm x,← smul_sub]
      rfl
    simpa only [one_smul,hs,smul_sub] using! hi
  have hh := (hd.fun_mul he).fun_mul hd.star
  simp only [zero_smul,map_zero,NormedSpace.exp_zero,star_one,one_mul,mul_one,sweep,zero_mul,
    mul_zero,sub_zero,add_zero,(motor_tangent S r Y).1,mul_neg] at hh
  exact hh.congr_deriv (by abel)


theorem reach_deriv (S : Finset (Fin n)) (r : ℝ) :
    HasFDerivAt (reach S r) ((ContinuousLinearEquiv.refl ℝ (Mat n)) : Mat n →L[ℝ] Mat n) 0 := by
  have hf := (reach_ana S r).differentiable (by simp) 0
  suffices fderiv ℝ (reach S r) 0 = (ContinuousLinearEquiv.refl ℝ (Mat n)).toContinuousLinearMap by
    rw [← this];exact hf.hasFDerivAt
  apply ContinuousLinearMap.ext
  intro Y
  have hd := (hasDerivAt_id' (0:ℝ)).smul_const Y
  rw [one_smul] at hd
  exact (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (zero_smul _ _).symm).unique (reach_line S r Y)

theorem reach_tangent (S : Finset (Fin n)) (r : ℝ) (hn : 0 < n) (Y : Mat n) :
    Tangent (reach S r Y) ↔ Tangent Y := by
  rw [reach,ad_tangent]
  have ht := (directions _).smul_mem r (axis_tangent S hn)
  exact ((directions n).add_mem_iff_right ht).trans
    ((directions n).sub_mem_iff_left (sweep_tangent S r Y hn))
end
end HeatKernel.FirstFoot.Branches
