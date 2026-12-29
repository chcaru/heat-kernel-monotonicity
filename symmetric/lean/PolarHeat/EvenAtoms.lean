/-
Use paired unit atoms so the zero frequency also has the right normalization.
-/
import PolarHeat.FrequencyMeasure

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Harmonic
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE ContDiff

variable {x y v u w : V} {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L : Submodule ℤ V} {r t : ℝ}

namespace Packet
variable (A : Packet V)


open Classical in
def pairAt (x y : V) : ℝ := (if x = y then 1 else 0) + (if x = -y then 1 else 0)

section
omit [InnerProductSpace ℝ V]
lemma pair_even (x : V) : Function.Even (pairAt x) := by
  intro y; rw [pairAt,neg_neg,add_comm,pairAt]

lemma pair_comm (x y : V) : pairAt x y = pairAt y x := by
  unfold pairAt
  have e : x = -y ↔ y = -x := by rw [← neg_eq_iff_eq_neg,eq_comm]
  rw [e,eq_comm (a := x) (b := y)]

lemma pair_nonneg (x y : V) : 0 ≤ pairAt x y := by
  unfold pairAt;split_ifs <;> norm_num

lemma atoms {S : Finset V} (hx : x ∈ S) (hn : -x ∈ S) (g : V → ℝ) :
    ∑ y ∈ S, pairAt x y * g y = g x + g (-x) := by
  classical
  simp only [pairAt,← neg_eq_iff_eq_neg, add_mul,ite_mul,one_mul,zero_mul,sum_add_distrib]
  simp [hx,hn,Finset.sum_ite_eq]

lemma value (x : V) : A.weight (pairAt x) = 2 * A.c x := by
  by_cases hx : x ∈ A.S
  · unfold weight
    simp_rw [mul_comm (A.c _)]
    rw [atoms hx (A.mem_neg.mpr hx),A.even x,two_mul]
  rw [A.outside _ hx,mul_zero]
  apply sum_eq_zero
  intro y hy
  have he : x ≠ y := fun e => hx (e.symm ▸ hy)
  have hn : x ≠ -y := fun e => hx (e.symm ▸ A.mem_neg.mpr hy)
  simp [pairAt,he,hn]
end

lemma recover {B : Packet V} (he : A.poly = B.poly) (x : V) : A.c x = B.c x := by
  obtain ⟨T,ht⟩ := probe (pair_even x)
  exact mul_left_cancel₀ two_ne_zero (by rw [← A.value,← B.value,← A.read ht,← B.read ht,he])

end Packet
end
end PolarHeat.Harmonic
