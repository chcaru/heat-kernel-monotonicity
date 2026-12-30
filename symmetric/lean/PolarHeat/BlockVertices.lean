/-
Centering, sorted order, width and both internal points of contact with the parabola.
-/
import PolarHeat.BlockSums

open Finset Real Filter
open scoped Topology

namespace PolarHeat.TypeA
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

namespace Blocks

variable {n d k l : ℕ} {e : Fin n → V} {r m : ℝ} {x y z : V} {i j : Fin n}
    {L : Submodule ℤ V} {ι : Type} [Fintype ι] {R : ι → Factor V}

variable (g : Sizes n d k)
include g

lemma Sizes.center : ∑ i : Fin n, values d k i = 0 := by
  rw [← full,partial_sum le_rfl,top,min_eq_right (by have := g.lower;omega : k ≤ n),
    min_eq_right (by have := g.lower;omega : 2*k ≤ n),g.shift,b,Nat.cast_mul,Nat.cast_ofNat]
  ring

lemma Sizes.order : Antitone (values d k : Fin n → ℝ) := by
  intro i j hij
  have hh : i.val ≤ j.val := hij
  unfold values
  apply sub_le_sub _ le_rfl
  apply add_le_add
  · split_ifs <;> first | exact le_rfl | omega | exact g.small.1.le
  split_ifs <;> first | exact le_rfl | omega | exact g.bpos.le

lemma Sizes.spread (i j : Fin n) : values d k i - values d k j < 1 := by
  apply lt_of_le_of_lt _ g.width
  unfold values
  split_ifs <;> linarith [g.small.1,g.bpos]

def cap (n l : ℕ) := (l:ℝ)*(n-l)/(2*n)

lemma Sizes.first_eq : top d k k = cap n k := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast g.ambient
  rw [top,min_self,min_eq_left (by omega : k ≤ 2*k),cap,b]
  field_simp
  nlinarith [g.shift]

omit g in
lemma last_eq (hl : 2*k ≤ l) : top d k l = k - l * p d := by
  rw [top,min_eq_right (by omega : k ≤ l),min_eq_right hl,b,Nat.cast_mul,Nat.cast_ofNat]
  ring

lemma Sizes.second_eq : top d k (2*k) = cap n (2*k) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast g.ambient
  rw [last_eq le_rfl,cap,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  nlinarith [congrArg ((k:ℝ)*·) g.shift]

end Blocks
end
end PolarHeat.TypeA
