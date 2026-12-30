/-
Costs of a mixed root and a doubled axis in all ranks.
-/
import PolarHeat.OrderedEnergy

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Harmonic

def duad (i j : Fin (n+1)) := unit i + unit j
def twice (i : Fin (n+1)) := (2:ℝ) • unit i

def middlePrice (n : ℕ) (m s : ℝ) := 2 + (2*(n:ℝ)-1)*m+s
def twicePrice (n : ℕ) (m s : ℝ) := 4 + 2*(n:ℝ)*m+s

lemma duad_binary (he : i ≠ j) (k) : duad i j k = 0 ∨ duad i j k = 1 := by
  simp only [duad,Pi.add_apply,unit]
  split_ifs <;> grind

lemma price_duad (he : i ≠ j) : price m s (duad i j) = middlePrice n m s := by
  let a := duad i j
  have ha (k) : a k = 0 ∨ a k = 1 := duad_binary he k
  have hs : ∑ k,a k = 2 := by simp [a,duad,unit,sum_add_distrib];norm_num
  have ht (k) : a k^2 = a k := by rcases ha k with h|h <;> norm_num [h]
  have hf (k p) : (if k = p then 0 else max (a k) (a p)) =
      a k + a p - a k*a p - (if k = p then a k else 0) := by
    rcases eq_or_ne k p with rfl|e
    · rcases ha k with h|h <;> norm_num [h]
    rcases ha k with h|h <;> rcases ha p with h'|h' <;> norm_num [e,h,h']
  change price m s a = _
  simp_rw [price,hf,ht,sum_sub_distrib,sum_add_distrib,← mul_sum,hs]
  simp [← sum_mul,← mul_sum,hs,middlePrice]
  ring

lemma price_twice (i : Fin (n+1)) : price m s (twice i) = twicePrice n m s := by
  have hf (k p) : (if k = p then (0:ℝ) else max (twice i k) (twice i p)) =
      2*(if k = p then 0 else max (unit i k) (unit i p)) := by
    split
    · simp
    exact (mul_max_of_nonneg _ _ two_pos.le).symm
  have hs : ∑ j,unit i j = 1 := by simp [unit]
  have ht : ∑ j,unit i j ^ 2 = 1 := by simp [unit,ite_pow]
  have he := price_unit (m := m) (s := s) i
  simp_rw [price,hs,ht,vectorPrice] at he
  simp_rw [price,hf,twice,Pi.smul_apply,smul_eq_mul,mul_pow,← mul_sum,ht,hs,twicePrice]
  linear_combination 2*he

end
end PolarHeat.ClassicalType
