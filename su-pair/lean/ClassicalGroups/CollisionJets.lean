/-
Permutation symmetry and the first two spatial derivatives of the divided difference at the collision point.
-/
import ClassicalGroups.TripleDifference

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}


theorem D_perm {f g : E n → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {p : Sn n} (he : ∀ z, g (perm p z) = f z) (i : Fin n) (z : E n) :
    D (column (p i)) g (perm p z) = D (column i) f z := by
  apply D_shift hg hf
  intro x
  rw [← perm_column,← perm_line,he]

theorem sum_D {f : E n → ℝ} (hf : ContDiff ℝ ∞ f)
    (he : ∀ (x : ℝ), f (x • total n) = f 0) : ∑ i, D (column i) f 0 = 0 := by
  simp only [D,← map_sum,sum_column]
  have h := D_line hf 0 (total n)
  simp only [zero_add,he] at h
  exact h.unique (hasDerivAt_const _ _)

namespace Family

variable (F : Family n)

def da (i j k : Fin n) := D (column k) (F.A i j) 0

def ha (i j k l : Fin n) := D (column k) (D (column l) (F.A i j)) 0

theorem da_perm (h : i ≠ j) (p : Sn n) (k : Fin n) :
    F.da (p i) (p j) (p k) = F.da i j k := by
  simpa only [da,perm_zero] using
    D_perm (F.A_smooth i j) (F.A_smooth _ _) (F.A_perm h p) k 0

theorem ha_perm (h : i ≠ j) (p : Sn n) (k l : Fin n) :
    F.ha (p i) (p j) (p k) (p l) = F.ha i j k l := by
  simpa only [ha,perm_zero] using
    D_perm (smooth_D (F.A_smooth i j) _) (smooth_D (F.A_smooth _ _) _)
      (D_perm (F.A_smooth i j) (F.A_smooth _ _) (F.A_perm h p) l) k 0

theorem da_exchange (h : i ≠ j) (k : Fin n) :
    F.da i j (Equiv.swap i j k) = F.da i j k := by
  have hh := F.da_perm h (Equiv.swap i j) k
  simp only [Equiv.swap_apply_left,Equiv.swap_apply_right,da,funext (F.A_swap h.symm)] at hh
  exact hh

theorem ha_exchange (h : i ≠ j) (k l : Fin n) :
    F.ha i j (Equiv.swap i j k) (Equiv.swap i j l) = F.ha i j k l := by
  have hh := F.ha_perm h (Equiv.swap i j) k l
  simp only [Equiv.swap_apply_left,Equiv.swap_apply_right,ha,funext (F.A_swap h.symm)] at hh
  exact hh

theorem ha_symm (i j k l : Fin n) : F.ha i j k l = F.ha i j l k :=
  mixed (F.A_smooth i j) _ _ _

theorem da_sum (h : i ≠ j) : ∑ k, F.da i j k = 0 := by
  apply sum_D (F.A_smooth i j)
  intro x
  simpa using F.A_shift h 0 x

theorem ha_sum (h : i ≠ j) (l : Fin n) : ∑ k, F.ha i j k l = 0 := by
  apply sum_D (smooth_D (F.A_smooth i j) (column l))
  intro x
  apply D_shift (F.A_smooth i j) (F.A_smooth i j)
  intro r
  rw [zero_add,add_comm,F.A_shift h]

end Family
end
end HeatKernel.FirstFoot.Branches
