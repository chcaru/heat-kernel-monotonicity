/-
The empty blade is cyclic for right multiplication. A central element in even dimension is a scalar.
-/
import SpinCover.SpinBlades

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.Spin
noncomputable section

open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped ComplexConjugate InnerProductSpace

variable {n : ℕ} {i j : Fin n}

def nil (n : ℕ) : Word n := fun _ => false
abbrev word (s : Word n) : AlgebraSpace n := EuclideanSpace.single s 1

theorem letter_nil (i : Fin n) : letter (nil n) i = 1 := rfl

theorem nil_commutes (i : Fin n) : L i (word (nil n)) = R i (word (nil n)) := by
  ext s
  simp only [L,R,jump_apply,word,PiLp.single_apply]
  split
  · rename_i h
    have he : s = flip i (nil n) := by rw [← h,flip_self]
    simp [he,sign_flip]
    simp [sign,letter_nil]
  simp

theorem L_R_word {x : AlgebraSpace n} (h : ∀ i, L i x = R i x)
    {s : Word n} (hs : x s ≠ 0) (i : Fin n) : letter s i = sign univ s := by
  have he := congrArg (fun y : AlgebraSpace n => y (flip i s)) (h i)
  simp only [L,R,jump_apply,sign_flip,mem_Iio,mem_Ioi,lt_self_iff_false,ite_false,flip_self] at he
  rw [← left_right s i,mul_right_cancel₀ hs he,sign_sq,one_mul]

theorem only_nil (hn : Even n) {x : AlgebraSpace n} (h : ∀ i, L i x = R i x) :
    x = x (nil n) • word (nil n) := by
  ext s
  by_cases he : s = nil n
  · simp [he,word]
  have hx : x s = 0 := by
    by_contra hs
    have hi := L_R_word h hs
    have hf : ∀ i, s i = true := by
      have hn' : ∃ i, s i = true := by
        by_contra! hu
        exact he (funext (fun i => Bool.eq_false_iff.mpr (hu i)))
      obtain ⟨i,hai⟩ := hn'
      intro j
      have hh := (hi j).trans (hi i).symm
      cases hj : s j
      · norm_num [letter,hj,hai] at hh
      rfl
    have hu : sign univ s = 1 := by simp [sign,letter,hf,hn.neg_one_pow]
    apply he
    funext i
    have hh := (hi i).trans hu
    norm_num [letter,hf] at hh
  simp [hx,word,he]

theorem step_word (s : Word n) (i) : R i (word s) = sign (Ioi i) s • word (flip i s) := by
  ext t
  have he : flip i t = s ↔ t = flip i s := by
    constructor
    · intro h;rw [← h,flip_self]
    · intro h;rw [h,flip_self]
  simp only [R,jump_apply,word,PiLp.single_apply,he,PiLp.smul_apply,smul_eq_mul]
  by_cases h : t = flip i s <;> simp [h,sign_flip]
end
end HeatKernel.Spin
