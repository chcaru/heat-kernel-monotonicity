/-
Derivatives of the one-versus-rest cut at the origin.
-/
import ClassicalGroups.CentralFamily

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}


def along (f : E n → ℝ) (z u : E n) := fun r : ℝ => f (z+r • u)

theorem along_smooth {f : E n → ℝ} (hf : ContDiff ℝ ∞ f) (z u : E n) :
    ContDiff ℝ ∞ (along f z u) := hf.comp (by fun_prop)

theorem along_d {f : E n → ℝ} (hf : ContDiff ℝ ∞ f) (z u : E n) :
    deriv (along f z u) = along (D u f) z u :=
  funext fun x => (d_line (diff hf) z u x).deriv

theorem along_first {f : E n → ℝ} (hf : ContDiff ℝ ∞ f) (z u : E n) :
    deriv (along f z u) 0 = D u f z := (D_line hf z u).deriv

theorem unitCut (h : i ≠ j) : Cut {i} i j := ⟨by simp,by simp [h.symm]⟩

theorem step_single (i : Fin n) : step {i} = column i := by simp [step]

theorem one_pos (h : i ≠ j) : 0 < q n 1 := by simpa using q_pos (unitCut h)

namespace Family

variable (F : Family n)

theorem one_deriv (h : i ≠ j) (s : ℝ) :
    deriv (along F.val (origin n s) (column i)) =
      fun r => q n 1 * (r * along (F.A i j) (origin n s) (column i) r) := by
  ext r
  simpa only [along,atBlock,step_single,card_singleton] using!
    (F.block_derivative (unitCut h) s r).deriv

theorem one_second (h : i ≠ j) (s : ℝ) :
    D (column i) (F.G i) (origin n s) = q n 1 * F.A i j (origin n s) := by
  rw [G,← D2_line F.smooth]
  change iteratedDeriv 2 (along F.val _ _) _ = _
  rw [iteratedDeriv_succ',F.one_deriv h,iteratedDeriv_one]
  have hd := (diff (along_smooth (F.A_smooth i j) (origin n s) (column i)) 0).hasDerivAt
  simpa [along] using (((hasDerivAt_id' 0).mul hd).const_mul (q n 1)).deriv

theorem one_higher (h : i ≠ j) :
    iteratedDeriv 3 (along F.val 0 (column i)) 0 = 2*q n 1*F.da i j i ∧
    iteratedDeriv 4 (along F.val 0 (column i)) 0 = 3*q n 1*F.ha i j i i := by
  have hd := F.one_deriv h 0
  rw [origin_zero] at hd
  let A := along (F.A i j) 0 (column i)
  have hh : ContDiff ℝ ∞ A := along_smooth (F.A_smooth _ _) _ _
  have he : deriv A 0 = F.da i j i := along_first (F.A_smooth i j) _ _
  have he2 : iteratedDeriv 2 A 0 = F.ha i j i i := D2_line (F.A_smooth i j) _ _
  change deriv _ = fun r => q n 1 * (id r * A r) at hd
  have hs := (contDiff_id.mul hh : ContDiff ℝ ∞ (fun r => id r * A r))
  constructor
  · rw [iteratedDeriv_succ',hd,iteratedDeriv_const_mul _ ((contDiff_infty.mp hs _).contDiffAt),
      iteratedDeriv_fun_mul (by fun_prop) ((contDiff_infty.mp hh _).contDiffAt)]
    norm_num [sum_range_succ,Nat.choose,iteratedDeriv_id,he]
    ring
  rw [iteratedDeriv_succ',hd,iteratedDeriv_const_mul _ ((contDiff_infty.mp hs _).contDiffAt),
    iteratedDeriv_fun_mul (by fun_prop) ((contDiff_infty.mp hh _).contDiffAt)]
  norm_num [sum_range_succ,Nat.choose,iteratedDeriv_id,he2]
  ring

end Family
end
end HeatKernel.FirstFoot.Branches
