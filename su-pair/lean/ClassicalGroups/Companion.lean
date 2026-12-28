/-
A companion matrix depending smoothly on the first r power sums.
Its eigenvectors are the columns of the Vandermonde matrix.
-/
import ClassicalGroups.Vieta

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar


variable {r : ℕ}

abbrev AlgebraOp (r : ℕ) := Coord r →L[ℝ] Coord r

def monomials (r : ℕ) (u : ℝ) : Coord r := fun j => u^(j.val)

def shiftOp (r : ℕ) : AlgebraOp r :=
  ContinuousLinearMap.pi fun i => if h : i.val+1 < r then
    ContinuousLinearMap.proj (⟨i.val+1,h⟩ : Fin r) else 0

def lastOp (j : Fin r) : AlgebraOp r :=
  ContinuousLinearMap.pi fun i =>
    if i.val+1 < r then 0 else ContinuousLinearMap.proj j

def companion (y : Coord r) : AlgebraOp r :=
  shiftOp r + ∑ j, (-( (-1:ℝ)^(r-j.val) * (elementary_smooth (r-j.val) (Nat.sub_le r j.val)).choose y)) •
    lastOp (r := r) j

theorem companion_all : ContDiff ℝ ⊤ (@companion r) := by
  refine contDiff_const.add (ContDiff.sum (fun j _ => ?_))
  have h := (elementary_smooth (r-j.val) (Nat.sub_le r j.val)).choose_spec.1
  exact (contDiff_const.mul h).neg.smul contDiff_const

theorem companion_smooth : ContDiff ℝ 2 (@companion r) :=
  companion_all.of_le le_top

theorem companion_mono (x : Coord r) (i : Fin r) :
    companion (sums r x) (monomials r (x i)) = x i • monomials r (x i) := by
  have he (j : Fin r) :
      (elementary_smooth (r-j.val) (Nat.sub_le r j.val)).choose (sums r x) =
        elementary x (r-j.val) :=
    (elementary_smooth _ (Nat.sub_le r j.val)).choose_spec.2 x
  ext j
  simp only [companion,shiftOp,lastOp,_root_.add_apply,_root_.sum_apply,Pi.add_apply,
    Finset.sum_apply,_root_.smul_apply,Pi.smul_apply,smul_eq_mul,ContinuousLinearMap.pi_apply,he]
  by_cases hj : j.val + 1 < r
  · simp [hj,monomials,pow_succ']
  simp [hj,monomials]
  rw [← pow_succ',show j.val+1 = r by omega]
  simpa using root_last x i

theorem companion_pow (x : Coord r) (i : Fin r) (k : ℕ) :
    (companion (sums r x) ^ k) (monomials r (x i)) = (x i)^k • monomials r (x i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,map_smul,companion_mono,smul_smul,pow_succ]
end Polar
end
end HeatKernel.ClassicalGroups
