/-
Recover the remaining fourth-order entries using the common translation direction.
-/
import ClassicalGroups.TwoIndices

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}


namespace Family

variable (F : Family n)

theorem ha_out_left (h : Triple i j k) (hl : Triple i j l) :
    F.ha i j l i = F.ha i j k i := by
  simpa only [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne h.ik hl.ik,
    Equiv.swap_apply_of_ne_of_ne h.jk hl.jk] using F.ha_perm h.ij (Equiv.swap k l) k i

theorem ha_out_right (h : Triple i j k) : F.ha i j k j = F.ha i j k i := by
  simpa only [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne h.ik.symm h.jk.symm]
    using F.ha_exchange h.ij k i

theorem ha_out_diag (h : Triple i j k) (hl : Triple i j l) :
    F.ha i j l l = F.ha i j k k := by
  simpa only [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne h.ik hl.ik,
    Equiv.swap_apply_of_ne_of_ne h.jk hl.jk] using F.ha_perm h.ij (Equiv.swap k l) k k

theorem ha_middle (h : Triple i j k) :
    2*((n:ℝ)-1)*F.ha i j k i = F.ha i j k k - 3*F.ha i j i i := by
  have he := except_two (f := fun l => F.ha i j l i) h.ij
    (fun _ h1 h2 => F.ha_out_left h ⟨h.ij,h2.symm,h1.symm⟩)
  rw [F.ha_sum h.ij] at he
  linarith [F.ha_diff h]

theorem ha_outer (h : Triple i j k) (hl : Triple i j l) (hkl : k ≠ l) :
    ((n:ℝ)-3)*F.ha i j l k = -(2*F.ha i j k i + F.ha i j k k) := by
  let f := fun a => F.ha i j a k - if a = k then F.ha i j k k - F.ha i j l k else 0
  have ho (a : Fin n) (hi : a ≠ i) (hj : a ≠ j) : f a = F.ha i j l k := by
    by_cases ha : a = k
    · simp [f,ha]
    dsimp [f]
    rw [if_neg ha,sub_zero]
    simpa only [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne hl.ik hi.symm,
      Equiv.swap_apply_of_ne_of_ne hl.jk hj.symm,Equiv.swap_apply_of_ne_of_ne hkl (Ne.symm ha)]
      using F.ha_perm h.ij (Equiv.swap l a) l k
  have he := except_two h.ij ho
  simp only [f,sum_sub_distrib,sum_ite_eq',mem_univ,if_true,F.ha_sum h.ij,
    if_neg h.ik,if_neg h.jk,sub_zero,F.ha_symm i j i k,F.ha_symm i j j k,F.ha_out_right h] at he
  linarith

end Family
end
end HeatKernel.FirstFoot.Branches
