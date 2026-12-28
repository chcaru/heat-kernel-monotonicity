/-
The first Casimir gap, its two equality classes, and an actual label realizing the gap.
-/
import ClassicalGroups.BandPhase
import Mathlib.Data.Fin.Tuple.Sort

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Transitions
noncomputable section

open Turns Wronskians Weyl

variable {n : ℕ} {u : Vec n} {t : ℝ}

theorem split_gap {m : Fin n → ℤ} (hm : StrictMono m) :
    (∃ c : ℤ, ∀ i, m i = base n i + c) ∨
    ∃ k : ℕ, 0 < k ∧ k < n ∧ Monotone (m - band n k) := by
  cases n with
  | zero => exact .inl ⟨0,fun i => Fin.elim0 i⟩
  | succ n =>
    have h := Fin.strictMono_iff_lt_succ.mp hm
    by_cases e : ∀ i : Fin n, m i.castSucc + 1 = m i.succ
    · left
      refine ⟨m 0,fun i => ?_⟩
      induction i using Fin.induction with
      | zero => simp [base]
      | succ j ih =>
        rw [← e,ih]
        simp [base]
        ring
    · push Not at e
      obtain ⟨i,hi⟩ := e
      right
      refine ⟨i.val+1,by omega,by omega,Fin.monotone_iff_le_succ.mpr fun j => ?_⟩
      have hj := h j
      by_cases eq : i = j
      · subst j
        simp [band]
        omega
      · simp only [Pi.sub_apply,band,Fin.val_castSucc,Fin.val_succ]
        split_ifs <;> omega

theorem energy_increasing (hn : 0 < n) {m : Fin n → ℤ} (hm : StrictMono m) :
    casimir m = 0 ∨ first n < casimir m ∨
      first n = casimir m ∧ cosine 1 m = cos (2*π/n) := by
  rcases split_gap hm with ⟨c,hc⟩ | ⟨k,hk,he,hd⟩
  · left
    rw [show m = (fun i => base n i + c) from funext hc,energy_shift hn,base_energy hn]
  right
  have hu := (band_inc n k).monotone
  have hh := expand_ge hn hu hd
  rw [add_sub_cancel] at hh
  rcases band_gap hk he with h | ⟨h,hc⟩
  · exact .inl (h.trans_le hh)
  rcases hh.eq_or_lt with eq | lt
  · have he' : casimir (band n k + (m-band n k)) ≤ casimir (band n k) := by
      rw [add_sub_cancel,eq]
    obtain ⟨c,hc'⟩ := rigid hn hu hd he'
    have hm' : m = fun i => band n k i + c := by
      ext i
      simpa [add_comm] using sub_eq_iff_eq_add.mp (hc' i)
    exact .inr ⟨h.trans eq,by rw [hm',cos_shift hn,band_phase hn hc]⟩
  · exact .inl (h.trans_lt lt)

theorem spectral_gap (hn : 0 < n) {m : Fin n → ℤ} (hm : size m ≠ 0) :
    casimir m = 0 ∨ first n < casimir m ∨
      first n = casimir m ∧ cosine 1 m = cos (2*π/n) := by
  have hh := (Tuple.monotone_sort m).strictMono_of_injective
    (((nonsingular m).mp hm).comp (Tuple.sort m).injective)
  have h := energy_increasing hn hh
  rw [Torus.casimir_permute,cosine,show ∑ i, (m ∘ Tuple.sort m) i = ∑ i, m i from
    Equiv.sum_comp _ _] at h
  exact h


theorem representative (hn : 0 < n) (m : Fin n → ℤ) :
    ∃ q : Label n, ∃ c : ℤ, q.val = fun i => m i + c := by
  let s := ∑ i, m i
  let c := -(s / n)
  have hh : 0 < (n:ℤ) := by positivity
  have h : ∑ i, (m i + c) = s % n := by
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    change s + (n:ℤ)*(-(s/n)) = _
    rw [mul_neg,← sub_eq_add_neg,Int.emod_def]
  exact ⟨⟨_,by rw [h]; exact ⟨Int.emod_nonneg _ hh.ne',Int.emod_lt_of_pos _ hh⟩⟩,c,rfl⟩

theorem first_label (hn : 2 ≤ n) :
    ∃ m : Label n, size m.val ≠ 0 ∧ casimir m.val = first n := by
  have hn' : 0 < n := by omega
  obtain ⟨m,c,hc⟩ := representative hn' (band n 1)
  refine ⟨m,?_,?_⟩
  · rw [hc,nonsingular]
    exact fun i j e => (band_inc n 1).injective (add_right_cancel e)
  · rw [hc,energy_shift hn',band_energy hn' (show 1 ≤ n by omega),first]
    push_cast
    ring

theorem energy_nonneg (hn : 2 ≤ n) {m : Fin n → ℤ} (hm : size m ≠ 0) :
    0 ≤ casimir m := by
  rcases spectral_gap (by omega) hm with h|h|⟨h,_⟩ <;> linarith [first_pos hn]
end
end HeatKernel.FirstFoot.Transitions
