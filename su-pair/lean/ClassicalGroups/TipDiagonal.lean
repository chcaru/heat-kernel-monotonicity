/-
Evaluate the diagonal part of the trace, using the common-translation symmetry.
-/
import ClassicalGroups.TipSlices

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}


namespace Family

variable (F : Family n)

def M (i j : Fin n) (z : E n) := D (column i) (F.G j) z

theorem M_constant (j : Fin n) (z : E n) : ∑ a, F.M a j z = 0 := by
  simp only [M,D,← map_sum,sum_column]
  have h := D_line (F.G_smooth j) z (total n)
  simp_rw [F.G_shift] at h
  exact h.unique (hasDerivAt_const _ _)

theorem M_perm (p : Sn n) (i j : Fin n) (z : E n) :
    F.M (p i) (p j) (perm p z) = F.M i j z :=
  D_perm (F.G_smooth j) (F.G_smooth _) (fun z => F.G_perm p z j) i z

theorem M_diag (h : z.2 i = z.2 j) : F.M i i z = F.M j j z := by
  simpa only [Equiv.swap_apply_left,perm_fixed z h] using (F.M_perm (Equiv.swap i j) i i z).symm

theorem M_difference (h : i ≠ j) (z : E n) :
    F.M i i z - F.M i j z = F.A i j z + gap i j z * D (column i) (F.A i j) z := by
  have he : F.G i - F.G j = gap i j * F.A i j := (funext (F.A_eq h)).symm
  have hh := congrArg (fun f => D (column i) f z) he
  rw [D_sub (F.G_smooth i) (F.G_smooth j),D_mul (gap_smooth i j) (F.A_smooth i j)] at hh
  simpa [M,Dgap,h.symm] using hh

theorem M_entry (h : Triple i j k) (r : ℝ) :
    F.M k j (tip i r) = F.M j j (tip i r) - F.Y i j k r := by
  have he := F.M_difference h.jk.symm (tip i r)
  rw [show gap k j (tip i r) = 0 from sub_eq_zero.mpr (tip_same h.ik h.ij r),
    F.A_swap h.jk.symm,F.M_diag (tip_same h.ik h.ij r)] at he
  rw [Y]
  linarith

theorem trace_diag (h : Triple i j k) (r : ℝ) :
    ∑ a, F.M a a (tip i r) =
      F.X i j r + r * deriv (F.X i j) r + ((n:ℝ)-2)*F.Y i j k r := by
  have he := except_two (f := fun a => F.M a j (tip i r)) (a := F.M j j (tip i r) - F.Y i j k r)
    h.ij (fun a hi hj => by
      rw [F.M_entry ⟨h.ij,hj.symm,hi.symm⟩,Y,Y,F.A_last_eq hj.symm h.jk (tip_same hi.symm h.ik r)])
  rw [F.M_constant] at he
  have hg := F.M_difference h.ij (tip i r)
  rw [show gap i j (tip i r) = r by simp [gap,tip_val,h.ij.symm]] at hg
  rw [except_two (f := fun a => F.M a a (tip i r)) h.ij (a := F.M j j (tip i r))
    (fun a hi _ => F.M_diag (tip_same hi.symm h.ij r))]
  unfold X
  rw [F.ray_D]
  linarith

end Family
end
end HeatKernel.FirstFoot.Branches
