/-
Exact comparison of the central phase, Casimir and squared dimension with the three integer frequencies.
-/
import ClassicalGroups.FourLabels

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Transitions
noncomputable section

open Turns Wronskians Weyl
open HeatKernel.ClassicalGroups Six

variable {t : ℝ}

theorem sign_int (a : ℤ) : parity a = (-1:ℝ)^a := by
  rcases a with j|j
  · simp [parity]
  change (-1:ℝ)^(j+1) = _
  rw [Int.negSucc_eq,zpow_neg,show (j:ℤ)+1 = ↑(j+1) by simp,zpow_natCast,← inv_pow]
  simp

theorem lab_cosine (z : Modes) : cosine 1 (lab z) = -(∏ i, parity (z i)) := by
  rw [cosine,fourth_root,lab_sum]
  simp_rw [sign_int]
  rw [Lattice.sign_product,Fin.sum_univ_three]
  change _ = -(-1:ℝ)^total z
  have he : 2 * (total z % 2) - (Weyl.degree 4 : ℤ) = 2 * (total z % 2 - 3) := by
    norm_num [Weyl.degree]; ring
  rw [he,zpow_mul,show Complex.I ^ (2:ℤ) = -1 from Complex.I_sq]
  by_cases h : total z % 2 = 0
  · have hh : Even (total z) := Int.even_iff.mpr h
    rw [hh.neg_one_zpow,h,show (0:ℤ)-3 = -3 by norm_num,
      (show Odd (-3:ℤ) by decide).neg_one_zpow]
    norm_num
  have hh : Odd (total z) := Int.odd_iff.mpr (by omega)
  rw [hh.neg_one_zpow,show total z % 2 = 1 by omega,show (1:ℤ)-3 = -2 by norm_num,
    (show Even (-2:ℤ) by decide).neg_one_zpow]
  norm_num

theorem lab_casimir (z : Modes) : casimir (lab z) = energy3 z - 5 := by
  norm_num [casimir,rhoSq,squares,energy3,Fin.sum_univ_four,lab,total,Matrix.cons_val_two,
    Matrix.cons_val_three,Matrix.tail_cons]
  ring

theorem vand4 (m : Fin 4 → ℤ) : vandermonde m =
    (((m 0:ℂ)-m 1) * (m 0-m 2:ℂ) * (m 0-m 3:ℂ)) *
      ((m 1-m 2:ℂ) * (m 1-m 3:ℂ)) * (m 2-m 3:ℂ) := by
  rw [vandermonde_product,Fin.prod_univ_four,
    show Ioi (0:Fin 4) = {1,2,3} by decide,show Ioi (1:Fin 4) = {2,3} by decide,
    show Ioi (2:Fin 4) = {3} by decide,show Ioi (3:Fin 4) = ∅ by decide]
  rw [prod_insert (by decide : (1:Fin 4) ∉ ({2,3}:Finset _)),
    prod_insert (by decide : (2:Fin 4) ∉ ({3}:Finset _)),
    prod_insert (by decide : (2:Fin 4) ∉ ({3}:Finset _))]
  simp only [prod_singleton,prod_empty,mul_one,mul_assoc]

theorem lab_dim (z : Modes) : size (lab z) = -Six.weight z / 12 := by
  apply Complex.ofReal_injective
  rw [dimension_real,dimension,vand4]
  norm_num [Six.weight,lab,total,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.tail_cons,factorials,Fin.prod_univ_four,Nat.factorial]
  ring
theorem lab_term (t : ℝ) (z : Modes) : wave 1 t (lab z) = heatTerm t z := by
  rw [wave,lab_casimir,lab_cosine,lab_dim,heatTerm]
  norm_num [Nat.factorial]
  ring

theorem fourth (ht : 0 < t) :
    density t (scalar (0:Fin 4) 1) = Family.evenSO.radial t (0 : Coord 3) := by
  have he := (lab_injective.hasSum_iff (f := fun m : Label 4 => wave 1 t m.val) missed).mpr
    (central_sum 0 1 ht)
  exact (he.congr_fun (fun z => (lab_term t z).symm)).unique (Six.series ht)
end
end HeatKernel.FirstFoot.Transitions
