/-
Only the two end steps can have the gap energy. We use the first
drop in the excess over the staircase, leaving an antitone remainder.
-/
import CommonRay.Frequency

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Gaussian Lattice RayCount Laurent Contour Sampling

variable {n : ℕ}

theorem sorted {m : Fin n → ℤ} (hm : Function.Injective m) :
    ∃ p : Equiv.Perm (Fin n), StrictAnti (m ∘ p) := by
  let p := Tuple.sort (fun i => -m i)
  have h : Antitone (m ∘ p) := by
    intro i j hij
    have hh : -m (p i) ≤ -m (p j) := Tuple.monotone_sort (fun i => -m i) hij
    exact neg_le_neg_iff.mp hh
  exact ⟨p,h.strictAnti_of_injective (hm.comp p.injective)⟩

theorem excess {m : Fin n → ℤ} (hm : StrictAnti m) :
    Antitone (fun i => m i - staircase n i) := by
  cases n with
  | zero => intro i; exact Fin.elim0 i
  | succ l =>
    apply Fin.antitone_iff_succ_le.mpr
    intro i
    have he := hm (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
    simp only [staircase,consecutive,Fin.val_succ,Fin.val_castSucc]
    omega

theorem step_anti (n k : ℕ) : Antitone (step n k) := by
  intro i j hij
  simp only [step,staircase,consecutive]
  split_ifs <;> omega

theorem split_excess (hn : 0 < n) {m : Fin n → ℤ} (hm : StrictAnti m) :
    (∃ c : ℤ, m = fun i => staircase n i + c) ∨
    ∃ k : ℕ, 0 < k ∧ k < n ∧ Antitone (fun i => m i - step n k i) := by
  let z : Fin n := ⟨0,hn⟩
  let r := fun i => m i - staircase n i
  have hr : Antitone r := excess hm
  let s := univ.filter fun i => r i < r z
  by_cases hs : s.Nonempty
  · let a := s.min' hs
    have ha : r a < r z := (mem_filter.mp (s.min'_mem hs)).2
    have ha' : a ≠ z := ne_of_apply_ne r ha.ne
    have hg : ∀ i, i < a → r i = r z := by
      intro i hi
      refine le_antisymm (hr (show z ≤ i from Nat.zero_le _)) (not_lt.mp fun he => ?_)
      exact hi.not_ge (s.min'_le i (mem_filter.mpr ⟨mem_univ _,he⟩))
    have ha₀ : a.val ≠ 0 := fun e => ha' (Fin.ext e)
    refine Or.inr ⟨a.val,Nat.pos_of_ne_zero ha₀,a.isLt,?_⟩
    intro i j hij
    have h := hr hij
    have he : ∀ k, m k - step n a.val k =
        r k - if k.val < a.val then 1 else 0 := by
      intro k
      simp only [step,r]
      ring
    simp only [he]
    by_cases hi : i.val < a.val
    · rw [if_pos hi]
      by_cases hj : j.val < a.val
      · rw [if_pos hj]
        omega
      rw [if_neg hj,hg i hi]
      have h' := hr (show a ≤ j from le_of_not_gt hj)
      omega
    have hj : ¬ j.val < a.val := by omega
    rw [if_neg hi,if_neg hj]
    omega
  left
  refine ⟨r z,funext fun i => ?_⟩
  have h : r z ≤ r i := not_lt.mp (fun hi =>
    hs ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)
  have h' : r i = r z := le_antisymm (hr (show z ≤ i from Nat.zero_le _)) h
  exact (sub_eq_iff_eq_add'.mp h')

theorem classes (hn : 0 < n) {m : Fin n → ℤ} (hm : StrictAnti m) :
    (∃ c : ℤ, m = fun i => staircase n i + c) ∨
    (∃ k : ℕ, (k = 1 ∨ k = n-1) ∧ ∃ c : ℤ, m = fun i => step n k i + c) ∨
    gap n < casimir m := by
  rcases split_excess hn hm with h|⟨k,hk,hl,ha⟩
  · exact Or.inl h
  right
  obtain ⟨h1,h2⟩ := step_min hn hk hl
  let z : Fin n := ⟨0,hn⟩
  let c := m z - step n k z
  by_cases hh : m = fun i => step n k i + c
  · rcases h1.eq_or_lt with he|he
    · exact Or.inl ⟨k,h2.mp he.symm,c,hh⟩
    · rw [hh,translate]
      exact Or.inr he
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hh
  exact Or.inr (h1.trans_lt (strict_level (step_anti n k) ha i z
    (fun e => hi (sub_eq_iff_eq_add'.mp e))))

end
end HeatKernel.FirstFoot.CommonRay
