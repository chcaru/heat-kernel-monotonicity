/-
Differentiate the triple identity twice. This relates three possible Hessian entries.
-/
import ClassicalGroups.CollisionJets

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}


theorem D_sub {f g : E n → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (u : E n) : D u (f-g) = D u f - D u g := by
  funext x
  rw [D,fderiv_sub (diff hf x) (diff hg x)]
  rfl

theorem Dgap (i k : Fin n) (l : Fin n) (z : E n) :
    D (column l) (gap i k) z = (if i = l then (1:ℝ) else 0) - (if k = l then 1 else 0) := by
  have he : (fun x : ℝ => gap i k (z+x • column l)) =
      fun x => gap i k z + x*((if i = l then (1:ℝ) else 0) - (if k = l then 1 else 0)) := by
    funext x
    simp [gap,column,ei,Pi.single_apply]
    split_ifs <;> ring
  have hh := D_line (gap_smooth i k) z (column l)
  rw [he] at hh
  exact hh.unique (by simpa using ((hasDerivAt_id' (0:ℝ)).mul_const
    ((if i = l then (1:ℝ) else 0) - (if k = l then 1 else 0))).const_add (gap i k z))

theorem D_mul {f g : E n → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (v : E n) :
    D v (f*g) = fun z => D v f z*g z + f z*D v g z := by
  funext z
  rw [D,fderiv_mul (diff hf _) (diff hg _)]
  simp [D,smul_eq_mul,mul_comm,add_comm]

namespace Family

variable (F : Family n)

theorem B_zero (_h : Triple i j k) : F.B i j k 0 = F.da i j i - F.da k j i := by
  rw [B,quotient_zero _ (show gap i k 0 = 0 by simp [gap]),
    D_sub (F.A_smooth i j) (F.A_smooth k j)]
  rfl

theorem B_deriv_symm (h : Triple i j k) :
    D (column i) (F.B i j k) 0 = D (column j) (F.B i j k) 0 := by
  have he := D_perm (F.B_smooth i j k) (F.B_smooth _ _ _) (F.B_perm h (Equiv.swap i j)) i 0
  simp only [Equiv.swap_apply_left,Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne
    h.ik.symm h.jk.symm,perm_zero,funext (F.B_left h.left)] at he
  exact he.symm

theorem B_deriv (h : Triple i j k) (l : Fin n) :
    F.ha i j l i - F.ha k j l i =
    D (column l) (F.B i j k) 0 +
      ((if i = l then (1:ℝ) else 0) - (if k = l then 1 else 0)) * D (column i) (F.B i j k) 0 := by
  have he : D (column i) (F.A i j) - D (column i) (F.A k j) =
      F.B i j k + gap i k * D (column i) (F.B i j k) := by
    rw [← D_sub (F.A_smooth i j) (F.A_smooth k j),
      show F.A i j - F.A k j = gap i k * F.B i j k from (funext (F.B_eq h)).symm,
      D_mul (gap_smooth i k) (F.B_smooth i j k)]
    ext z
    simp [Dgap i k,h.ik.symm]
  have hv := congrArg (fun f => D (column l) f 0) he
  rw [D_sub (smooth_D (F.A_smooth i j) _) (smooth_D (F.A_smooth k j) _)] at hv
  have hg : ContDiff ℝ ∞ (gap i k * D (column i) (F.B i j k)) := (gap_smooth i k).mul (smooth_D (F.B_smooth i j k) (column i))
  unfold ha
  refine Eq.trans hv ?_
  rw [D,fderiv_add (diff (F.B_smooth i j k) 0) (diff hg 0)]
  change _ + D (column l) (gap i k * D (column i) (F.B i j k)) 0 = _
  simp only [D_mul (gap_smooth i k) (smooth_D (F.B_smooth i j k) _),Dgap i k]
  simp [gap,D]
end Family
end
end HeatKernel.FirstFoot.Branches
