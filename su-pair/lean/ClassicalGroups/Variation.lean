/-
At an involution every positive power has the same first differential. Only diagonal blocks enter the second variation.
-/
import ClassicalGroups.Dimensions

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable [FiniteDimensional ℂ E]

variable {T : Anti E} {P : group T} {X Y : Op E}

theorem dB_dual (P : group T) (hx : X ∈ T.lie) : T.dual (dB P X) = dB P X := by
  rw [dB,map_smul,map_sub,T.dual_mul,T.dual_mul,Anti.skew_dual hx,rep_dual,
    ← rep_inv,rep_dual,rep_inv,star_star,neg_mul,mul_neg,neg_sub_neg]

theorem dB_eq (hp : P * P = 1) (X : Op E) :
    dB P X = (1/2:ℂ) • (B P * X - X * B P) := by
  rw [dB,inv_same hp,project_formula hp,two_smul,sub_mul,add_mul,one_mul,mul_sub,mul_add,mul_one]
  module

theorem dB_step (hp : P * P = 1) (X : Op E) :
    dB P X * B P + B P * dB P X = dB P X := by
  rw [dB_eq hp,smul_mul_assoc,mul_smul_comm,sub_mul,mul_sub,← mul_assoc (B P) (B P),
    mul_assoc X,project_idem hp,← mul_assoc]
  module

theorem dB_power (hp : P * P = 1) (X : Op E) (k : ℕ) :
    dPower (B P) (dB P X) (k+1) = dB P X := by
  induction k with
  | zero => simp [dPower]
  | succ k ih => rw [dPower_step,ih,project_pow hp,dB_step hp]

theorem dB_wave (hp : P * P = 1) (X : Op E) (k : ℕ) :
    dPower (B P) (dB P X) (k+1) * rep P + wave P (k+1) * X =
      B P * X * B P + dB P X := by
  rw [dB_power hp,project_wave hp,project_formula hp,dB_eq hp,two_smul,smul_mul_assoc,
    sub_mul,mul_sub,mul_sub,mul_add,mul_add,mul_one,mul_one,mul_assoc X,project_idem hp]
  module

theorem zero_wave (hp : P * P = 1) (X : Op E) :
    rep P * X = B P * X * B P - (1 - B P) * X * (1 - B P) + 2 • dB P X := by
  rw [project_formula hp,dB_eq hp,two_smul,two_smul,sub_mul,add_mul,one_mul,
    sub_mul,one_mul,mul_sub,mul_one,sub_mul]
  module
end Polar
end
end HeatKernel.ClassicalGroups
