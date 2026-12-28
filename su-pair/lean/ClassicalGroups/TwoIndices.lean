/-
The cubic coefficients and a quartic relation from differentiation at the diagonal.
-/
import ClassicalGroups.CollisionFormula

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}


theorem except_two {f : Fin n → ℝ} {a : ℝ} (h : i ≠ j)
    (h0 : ∀ k, k ≠ i → k ≠ j → f k = a) :
    ∑ k, f k = f i + f j + ((n:ℝ)-2)*a := by
  have he (k : Fin n) : f k =
      (if k = i then f i-a else 0) + (if k = j then f j-a else 0) + a := by
    by_cases h1 : k = i
    · simp [h1,h]
    by_cases h2 : k = j
    · simp [h2,h.symm]
    simp [h1,h2,h0 k h1 h2]
  rw [sum_congr rfl (fun x _ => he x)]
  simp [sum_add_distrib]
  ring

namespace Family

variable (F : Family n)

theorem da_out (h : Triple i j k) (hl : Triple i j l) : F.da i j l = F.da i j k := by
  simpa only [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne h.ik hl.ik,
    Equiv.swap_apply_of_ne_of_ne h.jk hl.jk] using F.da_perm h.ij (Equiv.swap k l) k

theorem da_in (h : i ≠ j) : F.da i j j = F.da i j i := by
  simpa only [Equiv.swap_apply_left] using F.da_exchange h i

theorem da_balance (h : Triple i j k) :
    2*F.da i j i + ((n:ℝ)-2)*F.da i j k = 0 := by
  have he := except_two (f := F.da i j) h.ij
    (fun _ h1 h2 => F.da_out h ⟨h.ij,h2.symm,h1.symm⟩)
  rw [F.da_sum h.ij,F.da_in h.ij] at he
  linarith

theorem da_cross (h : Triple i j k) : F.da k j i = F.da i j k := by
  simpa only [Equiv.swap_apply_left,Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne h.ij.symm h.jk] using F.da_perm h.ij (Equiv.swap i k) k

theorem B_pos (hn : 3 ≤ n) (h : Triple i j k) (ha : 0 < F.da i j i) : 0 < F.B i j k 0 := by
  rw [F.B_zero h,F.da_cross h]
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hb : F.da i j k < 0 := by nlinarith [F.da_balance h]
  linarith

theorem ha_cross (h : Triple i j k) : F.ha k j i i = F.ha i j k k := by
  simpa only [Equiv.swap_apply_left,Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne h.ij.symm h.jk] using F.ha_perm h.ij (Equiv.swap i k) k k

theorem ha_diff (h : Triple i j k) :
    2*(F.ha i j j i - F.ha i j k i) = F.ha i j i i - F.ha i j k k := by
  have a := F.B_deriv h i
  have b := F.B_deriv h j
  have he : F.ha k j j i = F.ha i j j k := by
    simpa only [Equiv.swap_apply_left,Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne h.ij.symm h.jk] using F.ha_perm h.ij (Equiv.swap i k) j k
  have hu : F.ha i j j k = F.ha i j i k := by
    simpa only [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne h.ik.symm h.jk.symm]
      using F.ha_exchange h.ij i k
  simp only [h.ik.symm,h.ij,h.jk.symm,if_false,if_true,F.B_deriv_symm h,
    F.ha_cross h,he,hu,F.ha_symm i j i k] at a b
  linarith

end Family
end
end HeatKernel.FirstFoot.Branches
