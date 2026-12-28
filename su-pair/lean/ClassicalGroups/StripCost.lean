/-
Two estimates on the forward variance and a lower bound on the backward variance.
-/
import ClassicalGroups.StripNeighbors

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}

open RatPoint

namespace Strip
variable {F : Strip} {j k d : ℕ}

variable {v p : ℝ} {P : Barrier}

theorem Holds.credit_bound (h : Holds F n t)
    (hv : (1 < p ∧ p*F.hi.value*((F.L:ℝ)+1) ≤ 9.869*F.L ∧ p ≤ 2*v*(p-1)) ∨
      (5.5 ≤ F.lo.value ∧ 0.52*F.hi.value*((F.L:ℝ)+1) ≤ (2*v+1)*F.L)) :
    credit n t ≤ v := by
  have hi := h.positive
  have ht := h.pos
  have hp : 0 < (F.L:ℝ) := by linarith [h.least_real]
  have he : opposite (n+1) t - 1 ≤ 2*v := by
    rcases hv with ⟨hl,hh,hu⟩|⟨hl,hu⟩
    · exact (forward_high (Nat.succ_pos n) ht hl (h.next_lower (by linarith) hh)).trans
        ((div_le_iff₀ (by linarith : 0 < p-1)).mpr hu)
    have hb : 5.5 ≤ (↑(n+1:ℕ):ℝ)*t := by rw [Nat.cast_succ]; linarith [h.lower]
    apply (forward_normal (Nat.succ_pos n) ht hb).trans
    apply le_of_mul_le_mul_right _ hp
    linarith only [h.next_upper,hu]
  have h1 : 0 ≤ opposite (n+1) t - 1 := by
    linarith [opposite_ge (Nat.succ_pos n) ht,(fraction_lt (Nat.succ_pos n) ht).1]
  rw [credit,share]
  linarith only [he,mul_nonneg (by positivity : 0 ≤ 1/(n:ℝ)^2) h1]

theorem Holds.debit_bound (h : Holds F n t) (hL : 14 ≤ F.L)
    (hp : 0 ≤ p) (he : p ≤ opposite (n-1) t-1) : 0.497*p ≤ debit n t := by
  have hi : (14:ℝ) ≤ n := by exact_mod_cast hL.trans h.left
  have hn := h.positive
  have hm : 0.497 ≤ share n := by
    rw [share];field_simp;nlinarith
  exact mul_le_mul hm he hp (by linarith)

end Strip
end
end HeatKernel.FirstFoot.Ensemble
