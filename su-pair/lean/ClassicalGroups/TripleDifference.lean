/-
A continuous obstruction to three distinct critical coordinates, extending through all collisions.
-/
import ClassicalGroups.GapQuotient

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}


structure Triple (i j k : Fin n) : Prop where
  ij : i ≠ j
  jk : j ≠ k
  ik : i ≠ k

theorem Triple.left (h : Triple i j k) : Triple j i k :=
  ⟨h.ij.symm,h.ik,h.jk⟩

theorem Triple.perm (h : Triple i j k) (p : Sn n) : Triple (p i) (p j) (p k) :=
  ⟨p.injective.ne h.ij,p.injective.ne h.jk,p.injective.ne h.ik⟩

namespace Family

variable (F : Family n)

theorem A_equal (h : Triple i j k) (hz : z.2 i = z.2 k) : F.A i j z = F.A k j z := by
  simpa only [perm_fixed z hz,Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne h.ij.symm h.jk]
    using (F.A_perm h.ij (Equiv.swap i k) z).symm

def B (i j k : Fin n) := quotient (column i) (gap i k) (F.A i j - F.A k j)

theorem B_smooth (i j k : Fin n) : ContDiff ℝ ∞ (F.B i j k) :=
  quotient_smooth _ (gap_smooth i k) ((F.A_smooth i j).sub (F.A_smooth k j))

theorem B_eq (h : Triple i j k) (z : E n) :
    gap i k z * F.B i j k z = F.A i j z - F.A k j z :=
  gap_factor h.ik ((F.A_smooth i j).sub (F.A_smooth k j))
    (fun _ he => sub_eq_zero.mpr (F.A_equal h he)) z

theorem B_perm (h : Triple i j k) (p : Sn n) (z : E n) :
    F.B (p i) (p j) (p k) (perm p z) = F.B i j k z := by
  refine gap_unique h.ik ((F.B_smooth (p i) (p j) (p k)).continuous.comp (perm_cont p))
    (F.B_smooth i j k).continuous ?_
  intro x hx
  apply mul_left_cancel₀ hx
  rw [F.B_eq h,Function.comp_apply,← gap_perm p i k x,F.B_eq (h.perm p),
    F.A_perm h.ij,F.A_perm h.jk.symm]

theorem B_left (h : Triple i j k) (z : E n) : F.B i j k z = F.B j i k z := by
  have hf := F.B_smooth i j k
  have hg := F.B_smooth j i k
  refine gap_unique h.ik hf.continuous hg.continuous ?_
  intro x hx
  refine mul_left_cancel₀ hx ?_
  refine gap_unique h.jk ((gap_smooth i k).continuous.mul hf.continuous)
    ((gap_smooth i k).continuous.mul hg.continuous) ?_
  intro y hy
  apply mul_left_cancel₀ hy
  simp only [Pi.mul_apply]
  rw [F.B_eq h,mul_left_comm _ _ (F.B j i k y),F.B_eq h.left,F.A_swap h.ij.symm y,
    F.A_swap h.ik.symm y,F.A_swap h.jk.symm y]
  have he : gap i k y = gap i j y + gap j k y := by unfold gap;ring
  linear_combination F.A_eq h.ik y - F.A_eq h.ij y - F.A_eq h.jk y - F.A i j y * he

def Critical (z : E n) : Prop := ∀ i, F.G i z = 0

theorem no_three (h : Triple i j k) (hc : F.Critical z) (hb : F.B i j k z ≠ 0)
    (hij : z.2 i ≠ z.2 j) (hjk : z.2 j ≠ z.2 k) : z.2 i = z.2 k := by
  have he {i j} (hi : i ≠ j) (hd : z.2 i ≠ z.2 j) : F.A i j z = 0 := by
    apply (mul_eq_zero.mp _).resolve_left (show gap i j z ≠ 0 from sub_ne_zero.mpr hd)
    rw [F.A_eq hi,hc i,hc j,sub_zero]
  exact sub_eq_zero.mp ((mul_eq_zero.mp (show gap i k z * F.B i j k z = 0 by
    rw [F.B_eq h,he h.ij hij,he h.jk.symm hjk.symm,sub_zero])).resolve_right hb)

end Family
end
end HeatKernel.FirstFoot.Branches
