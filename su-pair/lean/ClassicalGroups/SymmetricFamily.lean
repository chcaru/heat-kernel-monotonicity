/-
Smooth families of symmetric functions of eigenangles modulo common translations.
-/
import ClassicalGroups.LineDivision

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n}


abbrev E (n : ℕ) := ℝ × Vec n
abbrev Sn (n : ℕ) := Equiv.Perm (Fin n)

def column (i : Fin n) : E n := (0,ei i)
def clock (n : ℕ) : E n := (1,0)
def total (n : ℕ) : E n := (0,1)
def origin (n : ℕ) (s : ℝ) : E n := (s,0)

def perm (p : Sn n) (z : E n) : E n := (z.1,z.2 ∘ p.symm)

@[simp] theorem perm_column (p : Sn n) (i : Fin n) : perm p (column i) = column (p i) := by
  simp [perm,column,perm_unit]

@[simp] theorem perm_origin (p : Sn n) (r : ℝ) : perm p (origin n r) = origin n r := rfl

@[simp] theorem perm_zero (p : Sn n) : perm p 0 = 0 := rfl

theorem perm_line (p : Sn n) (u v : E n) (r : ℝ) :
    perm p (u + r • v) = perm p u + r • perm p v := rfl

theorem perm_fixed (z : E n) (h : z.2 i = z.2 j) : perm (Equiv.swap i j) z = z := by
  refine Prod.ext rfl (funext fun k => ?_)
  simp only [perm,Function.comp_apply,Equiv.symm_swap]
  by_cases hi : k = i
  · simp [hi,h]
  by_cases hj : k = j
  · simp [hj,h]
  rw [Equiv.swap_apply_of_ne_of_ne hi hj]

theorem sum_column (n : ℕ) : ∑ i : Fin n, column i = total n := by
  apply Prod.ext
  · simp [column,total,Prod.fst_sum]
  simpa [column,total,Prod.snd_sum] using sum_vector (1:Vec n)

structure Family (n : ℕ) where
  val : E n → ℝ
  smooth : ContDiff ℝ ∞ val
  symm : ∀ p z, val (perm p z) = val z
  shift : ∀ (r : ℝ) z, val (z + r • total n) = val z

namespace Family

variable (F : Family n) {z : E n}

def G (i : Fin n) := D (column i) F.val

theorem G_smooth (i : Fin n) : ContDiff ℝ ∞ (F.G i) := smooth_D F.smooth _

theorem G_perm (p : Sn n) (z : E n) (i : Fin n) :
    F.G (p i) (perm p z) = F.G i z := by
  apply D_shift F.smooth F.smooth
  intro x
  rw [← perm_column,← perm_line,F.symm]

theorem G_shift (i : Fin n) (r : ℝ) (z : E n) :
    F.G i (z+r • total n) = F.G i z := by
  apply D_shift F.smooth F.smooth
  intro x
  rw [add_right_comm,F.shift]

theorem G_equal (h : z.2 i = z.2 j) : F.G i z = F.G j z := by
  simpa only [perm_fixed z h,Equiv.swap_apply_left] using (F.G_perm (Equiv.swap i j) z i).symm

theorem sum_G (z : E n) : ∑ i, F.G i z = 0 := by
  simp only [G,D,← map_sum,sum_column]
  have h := D_line F.smooth z (total n)
  simp_rw [F.shift] at h
  exact h.unique (hasDerivAt_const _ _)

end Family
end
end HeatKernel.FirstFoot.Branches
