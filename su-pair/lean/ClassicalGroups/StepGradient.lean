/-
Exact critical equation and value derivative on each block slice.
-/
import ClassicalGroups.StepVector

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}


variable {S : Finset (Fin n)}

theorem sum_by_mem {f : Fin n → ℝ} {a b : ℝ}
    (ha : ∀ i ∈ S, f i = a) (hb : ∀ i ∉ S, f i = b) :
    ∑ i, f i = S.card*a + ((n:ℝ) - S.card)*b := by
  have he (i : Fin n) : f i = if i ∈ S then a else b := by
    split
    next h => exact ha i h
    next h => exact hb i h
  rw [sum_congr rfl (fun x _ => he x),sum_ite]
  have hn : S.card ≤ n := by simpa using S.card_le_univ
  simp [filter_notMem_eq_sdiff,card_sdiff_of_subset (subset_univ S),Nat.cast_sub hn]

def q (n k : ℕ) := k*((n:ℝ)-k)/n

theorem q_pos (h : Cut S i j) : 0 < q n S.card := by
  have ha : (0:ℝ) < S.card := by exact_mod_cast h.card.1
  have hb : (S.card:ℝ) < n := by exact_mod_cast h.card.2
  exact div_pos (mul_pos ha (sub_pos.mpr hb)) (ha.trans hb)

namespace Family

variable (F : Family n)

theorem G_inside (s r : ℝ) (ha : i ∈ S) (hb : k ∈ S) :
    F.G i (atBlock S s r) = F.G k (atBlock S s r) :=
  F.G_equal (by simp [block_val,ha,hb])

theorem G_outside (s r : ℝ) (ha : i ∉ S) (hb : k ∉ S) :
    F.G i (atBlock S s r) = F.G k (atBlock S s r) :=
  F.G_equal (by simp [block_val,ha,hb])

theorem G_block (h : Cut S i j) (s r : ℝ) :
    F.G i (atBlock S s r) =
      (((n:ℝ)-S.card)/n) * (r*F.A i j (atBlock S s r)) := by
  have ht := sum_by_mem (S := S) (f := fun l => F.G l (atBlock S s r))
    (fun _ hl => F.G_inside s r hl h.hi) (fun _ hl => F.G_outside s r hl h.hj)
  rw [F.sum_G] at ht
  have hn : (0:ℝ) < n := by exact_mod_cast Fin.pos i
  have he := F.A_eq h.ne (atBlock S s r)
  rw [h.gap] at he
  rw [he]
  field_simp
  linarith

theorem critical_block (h : Cut S i j) (s r : ℝ) :
    F.Critical (atBlock S s r) ↔ r = 0 ∨ F.A i j (atBlock S s r) = 0 := by
  have he := F.A_eq h.ne (atBlock S s r)
  rw [h.gap] at he
  rw [← mul_eq_zero,he]
  constructor
  · intro hc
    rw [hc,hc,sub_zero]
  intro hh k
  have hi := F.G_block h s r
  rw [he,hh,mul_zero] at hi
  by_cases hk : k ∈ S
  · rw [F.G_inside s r hk h.hi,hi]
  rw [F.G_outside s r hk h.hj,← sub_eq_zero.mp hh,hi]

theorem block_derivative (h : Cut S i j) (s r : ℝ) :
    HasDerivAt (fun x => F.val (atBlock S s x))
      (q n S.card * (r*F.A i j (atBlock S s r))) r := by
  have he : D (step S) F.val (atBlock S s r) = q n S.card * (r*F.A i j (atBlock S s r)) := by
    rw [D_step]
    change ∑ l ∈ S, F.G l (atBlock S s r) = _
    rw [sum_congr rfl (fun l hl => F.G_inside s r (i := l) hl h.hi),
      sum_const,nsmul_eq_mul,F.G_block h,q]
    ring
  rw [← he]
  exact d_line (diff F.smooth) _ _ _

end Family
end
end HeatKernel.FirstFoot.Branches
