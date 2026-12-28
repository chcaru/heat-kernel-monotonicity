/-
Every regular exponent list has signed column coordinates, unique up to translation after setting the zeroth multiplicity to zero.
-/
import ClassicalGroups.ShapePay

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.LateTime
noncomputable section

open Weyl Transitions Moves

variable {n : ℕ} {T t : ℝ} {m : Fin n → ℤ}


theorem jump (i : Fin n) (k : Fin (n+1)) :
    col k i.succ - col k i.castSucc = if i.succ = k then 1 else 0 := by
  simp only [col,ite_apply,left,right,Fin.lt_def,Fin.ext_iff,Fin.val_succ,Fin.val_castSucc]
  split_ifs <;> omega

theorem difference (g : Counts (n+1)) (i : Fin n) :
    draw g i.succ - draw g i.castSucc = g i.succ := by
  rw [draw_at,draw_at,← sum_sub_distrib]
  simp only [← mul_sub,jump,mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,if_true]

def gaps {n : ℕ} (p : Shape (n+1)) : Counts (n+1) :=
  Fin.cons 0 (fun i => (p i.succ - p i.castSucc).toNat)

theorem encode {p : Shape (n+1)} (hp : Monotone p) :
    ∃ c : ℤ, ∀ i, p i = draw (gaps p) i + c := by
  refine ⟨p 0 - draw (gaps p) 0,fun i => ?_⟩
  induction i using Fin.induction with
  | zero => ring
  | succ i ih =>
    have h := difference (gaps p) i
    rw [gaps,Fin.cons_succ,Int.toNat_of_nonneg (sub_nonneg.mpr (hp (Fin.castSucc_le_succ i)))] at h
    unfold gaps at *
    omega

theorem regular (hm : StrictMono m) :
    ∃ g : Counts n, ∃ c : ℤ, m = fun i => (base n + draw g) i + c := by
  cases n with
  | zero => exact ⟨0,0,funext fun i => Fin.elim0 i⟩
  | succ n =>
    obtain ⟨c,hc⟩ := encode (strict_diff hm)
    refine ⟨gaps (m - base (n+1)),c,funext fun i => ?_⟩
    specialize hc i
    rw [Pi.sub_apply] at hc
    rw [Pi.add_apply];omega

theorem same_label {l r : Label n} (h : ∃ c : ℤ, ∀ i, l.val i = r.val i + c) :
    l = r := by
  obtain ⟨c,hc⟩ := h
  have ht : ∑ i, l.val i = ∑ i, r.val i + (n:ℤ)*c := by
    simp only [hc,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hl := l.property
  have hr := r.property
  have he : c = 0 := by
    rcases lt_trichotomy c 0 with h|h|h
    · have := mul_le_mul_of_nonneg_left (show c ≤ -1 by omega) (Int.natCast_nonneg n)
      omega
    · exact h
    have := mul_le_mul_of_nonneg_left (show 1 ≤ c by omega) (Int.natCast_nonneg n)
    omega
  exact Subtype.ext (funext fun i => by rw [hc i,he,add_zero])
end
end HeatKernel.FirstFoot.LateTime
