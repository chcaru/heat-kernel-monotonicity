/-
A small rational arithmetic for replayable finite tables. Programs on pairs of integers reduce in the kernel. No floating point or native evaluator.
-/
import ClassicalGroups.FrequencyTest

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section




structure RatPoint where
  num : ℤ
  shift : ℕ

namespace RatPoint

def den (x : RatPoint) := x.shift+1
def value (x : RatPoint) : ℝ := (x.num:ℝ)/x.den

instance : NatCast RatPoint := ⟨fun n => ⟨n,0⟩⟩
instance (n : ℕ) : OfNat RatPoint n := ⟨⟨n,0⟩⟩
instance : Add RatPoint := ⟨fun x y => ⟨x.num*y.den+(x.den:ℤ)*y.num,x.den*y.den-1⟩⟩
instance : Sub RatPoint := ⟨fun x y => ⟨x.num*y.den-(x.den:ℤ)*y.num,x.den*y.den-1⟩⟩
instance : Mul RatPoint := ⟨fun x y => ⟨x.num*y.num,x.den*y.den-1⟩⟩
instance : Pow RatPoint ℕ := ⟨fun x k => ⟨x.num^k,x.den^k-1⟩⟩

def le (x y : RatPoint) : Bool := decide (x.num*y.den ≤ y.num*x.den)
def lt (x y : RatPoint) : Bool := decide (x.num*y.den < y.num*x.den)
def frac (n d : ℕ) : RatPoint := ⟨n,d-1⟩
def fixed (n : ℕ) : RatPoint := frac n 1000000

theorem den_pos (x : RatPoint) : 0 < x.den := Nat.succ_pos _
theorem positive (x : RatPoint) : (0:ℝ) < x.den := by exact_mod_cast den_pos x

theorem le_true (x y : RatPoint) : x.le y = true ↔ x.value ≤ y.value := by
  rw [le,decide_eq_true_eq,value,value,div_le_div_iff₀ x.positive y.positive]
  norm_cast
theorem lt_true (x y : RatPoint) : x.lt y = true ↔ x.value < y.value := by
  rw [lt,decide_eq_true_eq,value,value,div_lt_div_iff₀ x.positive y.positive]
  norm_cast

theorem value_nat (n : ℕ) : (n:RatPoint).value = n := by
  change (n:ℤ) / (↑(0+1:ℕ):ℝ) = (n:ℝ)
  simp
theorem value_lit (n : ℕ) :
    (OfNat.ofNat n:RatPoint).value = n := value_nat n

theorem value_add (x y : RatPoint) : (x+y).value = x.value+y.value := by
  change ((x.num*y.den+(x.den:ℤ)*y.num:ℤ):ℝ)/↑(x.den*y.den-1+1) = _
  rw [Nat.sub_add_cancel (Nat.mul_pos x.den_pos y.den_pos),value,value]
  push_cast
  exact (div_add_div _ _ x.positive.ne' y.positive.ne').symm

theorem value_sub (x y : RatPoint) : (x-y).value = x.value-y.value := by
  change ((x.num*y.den-(x.den:ℤ)*y.num:ℤ):ℝ)/↑(x.den*y.den-1+1) = _
  rw [Nat.sub_add_cancel (Nat.mul_pos x.den_pos y.den_pos),value,value]
  push_cast
  exact (div_sub_div _ _ x.positive.ne' y.positive.ne').symm

theorem value_mul (x y : RatPoint) : (x*y).value = x.value*y.value := by
  change ((x.num*y.num:ℤ):ℝ)/↑(x.den*y.den-1+1) = _
  rw [Nat.sub_add_cancel (Nat.mul_pos x.den_pos y.den_pos),value,value]
  push_cast
  rw [div_mul_div_comm]

theorem value_pow (x : RatPoint) (k : ℕ) : (x^k).value = x.value^k := by
  change ((x.num^k:ℤ):ℝ)/↑(x.den^k-1+1) = _
  rw [Nat.sub_add_cancel (pow_pos x.den_pos _),value,div_pow]
  push_cast;rfl

theorem value_frac {n d : ℕ} (h : 0 < d) : (frac n d).value = n/(d:ℝ) := by
  simp [value,den,frac,Nat.sub_add_cancel h]

end RatPoint
end
end HeatKernel.FirstFoot.Ensemble
