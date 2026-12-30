/-
Period reduction and the signs when merging the two bins p and 1 − p.
-/
import PolarHeat.ExceptionalFootValues

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Exceptional
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {a w : Fin n → V} {r m : ℝ} {x y z q d : V}
    {Q L : Submodule ℤ V} {i j k : Fin n} {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {e : Position n} {l : Row n} {B : List (Row n)}

variable {T : Table n} {u : Row n}

open Harmonic

lemma fifth : 4*cos (2*π/5) = √5-1 ∧ 1 < √5-1 := by
  rw [show 2*π/5 = 2*(π/5) by ring,cos_two_mul,cos_pi_div_five]
  constructor <;> nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 5),sqrt_nonneg 5]

def folded (p : ℝ) := min (Int.fract p) (1-Int.fract p)
def polarity (p : ℝ) : ℝ := if Int.fract p ≤ 1/2 then 1 else -1

lemma fold (p : ℝ) : sine p = sine (folded p) * polarity p := by
  have hh : sine (Int.fract p) = sine p := by
    rw [sine,sine,Int.fract,mul_sub,mul_comm (2*π) (↑⌊p⌋ : ℝ),sin_sub_int_mul_two_pi]
  rw [hh.symm,folded,polarity]
  split
  · rw [min_eq_left (by linarith),mul_one]
  rw [min_eq_right (by linarith),sine,sine,mul_sub,mul_one,sin_two_pi_sub]
  ring

lemma omit_bin (p : ℝ) (h : ¬(0 < folded p ∧ folded p < 1/2)) : sine (folded p) = 0 := by
  have h₀ : 0 ≤ folded p := le_min (Int.fract_nonneg p) (sub_nonneg.mpr (Int.fract_lt_one p).le)
  have hu : folded p ≤ 1/2 := by
    rw [folded,min_le_iff]
    by_cases h : Int.fract p ≤ 1/2
    · exact Or.inl h
    exact Or.inr (by linarith)
  have hh : folded p = 0 ∨ folded p = 1/2 := by grind
  rcases hh with b|b <;> rw [b,sine] <;> ring_nf <;> simp

end
end PolarHeat.Exceptional
