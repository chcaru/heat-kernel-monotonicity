/-
Unscaled integral coordinates of dual frequencies and strict comparison with one fundamental weight.
-/
import PolarHeat.ExceptionalMinimum
import PolarHeat.SignedBand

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


def mark (a : Fin n → V) (x : V) (i : Fin n) := ⟪x,a i⟫

def weight (r : ℝ) (w : Fin n → V) (i) := rescale r (w i)

namespace Frame
variable (h : Frame r a w)
include h

lemma dual_mark (i j) : mark a (weight r w i) j = if j = i then 1 else 0 := by
  rw [mark,weight,rescale,real_inner_smul_left,real_inner_comm,h.pair]
  split <;> simp [h.pos.ne']

lemma dual_int (i) : integerOn (lattice a) (weight r w i) := by
  intro z hz
  refine TypeA.integral_span ?_ hz
  rintro _ ⟨j,rfl⟩
  exact ⟨if j = i then 1 else 0,by rw [← mark,h.dual_mark];simp⟩

lemma dual_nonzero (i) : weight r w i ≠ 0 := by
  intro he
  have hi := h.dual_mark i i
  simp [he,mark] at hi

lemma dual_expand (x : V) : x = ∑ j,mark a x j • weight r w j := by
  conv_lhs => rw [h.expand x]
  refine sum_congr rfl fun i _ => ?_
  rw [label,rescale,real_inner_smul_left,mark,real_inner_comm (a i),weight,rescale,smul_smul,mul_comm]

lemma active (hx : integerOn (lattice a) x) (hn : x ≠ 0) (hd : ∀ j,0 ≤ mark a x j) :
    ∃ i, 1 ≤ mark a x i := by
  by_contra! he
  apply hn
  have hh (i) : mark a x i = 0 := by
    obtain ⟨b,hb⟩ := hx (a i) (Submodule.subset_span (Set.mem_range_self i))
    have h₁ : 0 ≤ (b:ℝ) := hb ▸ (hd i : 0 ≤ ⟪x,a i⟫)
    have h₂ : (b:ℝ) < 1 := hb ▸ (he i : ⟪x,a i⟫ < 1)
    have ha : 0 ≤ b := by exact_mod_cast h₁
    have hc : b < 1 := by exact_mod_cast h₂
    rw [mark,hb,show b = 0 by omega,Int.cast_zero]
  rw [h.dual_expand x]
  simp [hh]

lemma closer (hp : ∀ j,0 ≤ ⟪weight r w j,weight r w i⟫)
    (hd : ∀ j,0 ≤ mark a x j) (hi : 1 ≤ mark a x i) :
    ‖weight r w i‖^2 ≤ ‖x‖^2 ∧ (‖x‖^2 = ‖weight r w i‖^2 → x = weight r w i) := by
  have he : ‖weight r w i‖^2 ≤ ⟪x,weight r w i⟫ := by
    conv_rhs => lhs;rw [h.dual_expand x]
    rw [sum_inner]
    simp only [real_inner_smul_left]
    exact (show ‖weight r w i‖^2 ≤ mark a x i * ⟪weight r w i,weight r w i⟫ by
      rw [real_inner_self_eq_norm_sq];exact le_mul_of_one_le_left (sq_nonneg _) hi).trans
      (single_le_sum (f := fun j => mark a x j * ⟪weight r w j,weight r w i⟫)
        (fun j _ => mul_nonneg (hd j) (hp j)) (mem_univ i))
  have hb := sq_nonneg ‖x - weight r w i‖
  rw [norm_sub_sq_real] at hb
  refine ⟨by linarith,fun hq => ?_⟩
  by_contra hz
  have hu := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz)) 2
  rw [norm_sub_sq_real] at hu
  linarith

end Frame
end
end PolarHeat.Exceptional
