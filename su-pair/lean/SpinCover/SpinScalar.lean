/-
Intersection of the two commutants, in even dimension.
-/
import SpinCover.SpinVacuum

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.Spin
noncomputable section

open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped ComplexConjugate InnerProductSpace

variable {n : ℕ} {i j : Fin n}

theorem word_induction {P : Word n → Prop} (h0 : P (nil n))
    (h : ∀ s i, P s → P (flip i s)) (s : Word n) : P s := by
  let support (s : Word n) := univ.filter fun i => s i
  suffices ∀ k, ∀ s, (support s).card ≤ k → P s from this _ s le_rfl
  intro k
  induction k with
  | zero =>
    intro a ha
    suffices a = nil n by rwa [this]
    funext i
    cases hi : a i
    · rfl
    have ht := card_pos.mpr (show (support a).Nonempty from ⟨i,by simp [support,hi]⟩)
    omega
  | succ k ih =>
    intro a ha
    by_cases hx : a = nil n
    · rwa [hx]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    have ht : a i = true := Bool.eq_true_of_not_eq_false hi
    have hs : support (flip i a) = (support a).erase i := by
      ext j
      by_cases h : j = i <;> simp [support,flip,h,ht]
    have hh : (support (flip i a)).card ≤ k := by
      rw [hs,card_erase_of_mem (by simp [support,ht])]
      omega
    simpa only [flip_self] using h _ i (ih _ hh)

theorem scalar (hn : Even n) (P : Op (AlgebraSpace n))
    (hl : ∀ i : Fin n, P * L i = L i * P) (hr : ∀ i : Fin n, P * R i = R i * P) :
    ∃ z : ℂ, P = z • (1 : Op (AlgebraSpace n)) := by
  let x := P (word (nil n))
  have hv (i) : L i x = R i x := by
    change (L i * P) (word (nil n)) = (R i * P) (word (nil n))
    rw [← hl,← hr]
    exact congrArg P (nil_commutes i)
  let z := x (nil n)
  refine ⟨z,?_⟩
  have hp (s) : P (word s) = z • word s := by
    refine word_induction (P := fun a => P (word a) = z • word a) (only_nil hn hv) ?_ s
    intro a i h
    have he : P (R i (word a)) = R i (P (word a)) := congrArg
      (fun Q : Op (AlgebraSpace n) => Q (word a)) (hr i)
    rw [step_word,h,map_smul,map_smul,step_word,smul_comm z] at he
    exact (smul_right_injective _ (sign_nonzero _ _)) he
  apply ContinuousLinearMap.ext
  intro y
  conv_lhs => rw [← (EuclideanSpace.basisFun (Word n) ℂ).sum_repr y]
  conv_rhs => rw [← (EuclideanSpace.basisFun (Word n) ℂ).sum_repr y]
  rw [map_sum,map_sum]
  apply sum_congr rfl
  intro s _
  rw [map_smul,map_smul,EuclideanSpace.basisFun_apply]
  exact congrArg (_ • ·) (hp s)
end
end HeatKernel.Spin
