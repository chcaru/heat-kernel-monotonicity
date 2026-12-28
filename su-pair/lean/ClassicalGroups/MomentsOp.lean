/-
Coordinates for the radial calculation. The eigenvalues of the block
are x=(1+cos θ)/2, counted twice, with one extra 1 in odd dimension.
-/
import ClassicalGroups.GroupGreen

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable [FiniteDimensional ℂ E]

variable {T : Anti E} (P : group T)

def blockOp (A : Op E) : Op E := (1/4:ℂ) • (A + star A + 2 • (1 : Op E))

def B := blockOp (rep P)

def wave (k : ℕ) := B P ^ k * rep P

def moment (k : ℕ) := (tr (B P ^ k)).re / 2

@[simp] theorem B_star : star (B P) = B P := by simp [B,blockOp,add_comm]

@[simp] theorem B_fixed : T.twist (B P) = B P := by
  have h4 : conj (4:ℂ) = 4 := by rw [show (4:ℂ) = 2+2 by norm_num,map_add,map_ofNat]
  simp [B,blockOp,two_smul,h4]

@[simp] theorem B_dual : T.dual (B P) = B P := by rw [Anti.dual_def,B_star,B_fixed]

theorem B_commute : Commute (rep P) (B P) := by
  show rep P * B P = B P * rep P
  simp [B,blockOp,mul_add,add_mul,two_smul]

theorem B_comm (k : ℕ) : rep P * B P ^ k = B P ^ k * rep P :=
  ((B_commute P).pow_right _).eq

theorem B_comm' (k : ℕ) : star (rep P) * B P ^ k = B P ^ k * star (rep P) := by
  simpa using (congrArg star (B_comm P k)).symm

@[simp] theorem B_pow_fixed (k : ℕ) : T.twist (B P ^ k) = B P ^ k := by
  change T.ringMap (B P ^ k) = _
  rw [map_pow,show T.ringMap (B P) = B P from B_fixed P]

@[simp] theorem B_pow_dual (k : ℕ) : T.dual (B P ^ k) = B P ^ k := by simp [Anti.dual_def]

@[simp] theorem wave_fixed (k : ℕ) : T.twist (wave P k) = wave P k := by simp [wave]

@[simp] theorem tr_B (k : ℕ) : tr (B P ^ k) = (2:ℂ) * (moment P k : ℂ) := by
  rw [moment, Complex.ofReal_div, Complex.conj_eq_iff_re.mp (Anti.tr_real (B_pow_fixed P k))]
  push_cast
  ring

theorem B_four : (4:ℂ) • B P = rep P + star (rep P) + 2 • (1 : Op E) := by
  rw [B,blockOp,smul_smul]
  norm_num

theorem wave_trace (k : ℕ) :
    tr (wave P k) = 4 * (moment P (k+1) : ℂ) - 2 * (moment P k : ℂ) := by
  have hh := congrArg (fun A => tr (B P ^ k * A)) (B_four P)
  have he : tr (B P ^ k * star (rep P)) = tr (B P ^ k * rep P) := by
    rw [← T.tr_dual (B P ^ k * rep P),T.dual_mul,B_pow_dual,rep_dual,B_comm']
  simp only [mul_smul_comm,map_smul,smul_eq_mul,mul_add,map_add,he,← pow_succ,two_smul,
    mul_one,tr_B] at hh
  unfold wave
  linear_combination -hh / 2
end Polar
end
end HeatKernel.ClassicalGroups
