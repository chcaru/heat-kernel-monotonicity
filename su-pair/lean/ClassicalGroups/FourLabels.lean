/-
A3 to D3 on the even part of the weight lattice. The two odd sectors vanish after taking real parts at iI.
-/
import ClassicalGroups.Labels
import ClassicalGroups.SixSeries

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Transitions
noncomputable section

open Turns Wronskians Weyl
open HeatKernel.ClassicalGroups Six

variable {t : ℝ}

def total (z : Modes) := z 0 + z 1 + z 2

def lab (z : Modes) : Fin 4 → ℤ := ![total z - total z / 2, z 0 - total z/2,
  z 1 - total z / 2, z 2 - total z / 2]

theorem lab_sum (z : Modes) : ∑ i, lab z i = 2 * (total z % 2) := by
  simp only [lab,Fin.sum_univ_four,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  unfold total
  omega

def weightLabel (z : Modes) : Label 4 :=
  ⟨lab z,by rw [lab_sum]; omega⟩

def triple (m : Fin 4 → ℤ) : Modes :=
  let a := (m 0 - m 1 - m 2 - m 3) / 2
  ![m 1+a,m 2+a,m 3+a]

theorem split_lab (z : Modes) : triple (lab z) = z := by
  ext i
  fin_cases i <;> norm_num [show (⟨2,by decide⟩:Fin 3) = 2 from rfl,triple,lab,total,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.tail_cons] <;> omega

theorem lab_injective : Function.Injective weightLabel := by
  intro z w h
  exact (split_lab z).symm.trans ((congrArg triple (congrArg Subtype.val h)).trans (split_lab w))

theorem lab_image (m : Label 4) (h : (∑ i, m.val i) = 0 ∨ (∑ i, m.val i) = 2) :
    m ∈ Set.range weightLabel := by
  refine ⟨triple m.val,Subtype.ext ?_⟩
  change lab (triple m.val) = m.val
  rw [Fin.sum_univ_four] at h
  ext i
  fin_cases i <;> norm_num [show (⟨2,by decide⟩:Fin 4) = 2 from rfl,
    show (⟨3,by decide⟩:Fin 4) = 3 from rfl,lab,total,triple,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.tail_cons] <;> omega

theorem fourth_root : root 4 1 = Complex.I := by
  rw [root,Turns.phase]
  refine Eq.trans ?_ Complex.exp_pi_div_two_mul_I
  congr 1
  push_cast
  ring

theorem missed (m : Label 4) (h : m ∉ Set.range weightLabel) :
    wave 1 t m.val = 0 := by
  have hn := mt (lab_image m) h
  have hh := m.property
  have hs : (∑ i, m.val i) = 1 ∨ (∑ i, m.val i) = 3 := by omega
  have he : cosine 1 m.val = 0 := by
    rcases hs with e|e <;> rw [cosine,fourth_root,e] <;> norm_num [Weyl.degree]
    · change (Complex.I ^ (↑(5:ℕ):ℤ)).re = 0
      rw [zpow_natCast,pow_succ,show 4 = 2*2 by rfl,pow_mul,Complex.I_sq]
      norm_num
    · change (Complex.I ^ (↑(3:ℕ):ℤ)).re = 0
      rw [zpow_natCast,pow_succ,Complex.I_sq]
      norm_num
  rw [wave,he,zero_mul,zero_div]
end
end HeatKernel.FirstFoot.Transitions
