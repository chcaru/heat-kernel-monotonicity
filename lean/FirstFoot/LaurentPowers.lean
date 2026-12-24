/-
One geometric series with zero constant coefficient.
-/
import FirstFoot.LaurentBasic
import FirstFoot.Geometric

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

open IntegerLaw

namespace Laurent

def powers (a : ℝ) (i : ℤ) := if 0 < i then a^i.toNat else 0

variable {a : ℝ}

theorem powers_pos (ha : a ∈ Set.Ioo 0 1) (i : ℤ) : 0 ≤ powers a i := by
  unfold powers
  split
  · exact (pow_pos ha.1 _).le
  exact le_rfl

theorem powers_sum (ha : a ∈ Set.Ioo 0 1) : HasSum (powers a) (a/(1-a)) := by
  have h0 := sub_pos.mpr ha.2
  have h := ((geo_total ha).sub (hasSum_ite_eq (0:ℤ) (1-a))).div_const (1-a)
  rw [sub_sub_cancel] at h
  refine h.congr_fun fun i => ?_
  rcases lt_trichotomy i 0 with hi|hi|hi
  · simp [powers,geoMass,hi.not_ge,hi.ne,hi.not_gt]
  · simp [hi,powers,geoMass]
  simp [powers,geoMass,hi,hi.ne',hi.le,h0.ne']

theorem powers_square (a : ℝ) (j : ℤ) :
    conv (powers a) (powers a) j = D (powers a) j - powers a j := by
  rw [conv]
  by_cases hj : 0 < j
  · rw [tsum_eq_sum (s := Ico (1:ℤ) j)]
    · rw [sum_congr rfl (g := fun _ => a^j.toNat) (fun i hi => ?_),sum_const,Int.card_Ico,
        nsmul_eq_mul,← Int.cast_natCast,Int.toNat_of_nonneg (show 0 ≤ j-1 by omega),
        D,powers,if_pos hj,Int.cast_sub,Int.cast_one]
      · ring
      rw [mem_Ico] at hi
      rw [powers,powers,if_pos (by omega),if_pos (by omega),← pow_add,
        show i.toNat+(j-i).toNat = j.toNat by omega]
    intro i hi
    rw [mem_Ico] at hi
    unfold powers
    split_ifs <;> first | omega | ring
  have hz (i : ℤ) : powers a i*powers a (j-i) = 0 := by
    unfold powers
    split_ifs <;> first | omega | ring
  simp only [hz,tsum_zero]
  simp only [D,powers,if_neg hj,mul_zero,sub_zero]

theorem geom_label (ha : a ∈ Set.Ioo 0 1) :
    conv (powers a) (geom ha).mass = D (geom ha).mass := by
  funext j
  rw [conv]
  by_cases hj : 0 ≤ j
  · rw [tsum_eq_sum (s := Ioc (0:ℤ) j)]
    · rw [sum_congr rfl (g := fun _ => (1-a)*a^j.toNat) (fun i hi => ?_),sum_const,
        Int.card_Ioc,nsmul_eq_mul,sub_zero,← Int.cast_natCast,Int.toNat_of_nonneg hj]
      · simp [D,geom,geoMass,hj]
      rw [mem_Ioc] at hi
      change powers a i * geoMass a (j-i) = _
      rw [powers,geoMass,if_pos hi.1,if_pos (by omega),mul_left_comm,← pow_add,
        show i.toNat+(j-i).toNat = j.toNat by omega]
    intro i hi
    rw [mem_Ioc] at hi
    change powers a i * geoMass a (j-i) = 0
    unfold powers geoMass
    split_ifs <;> first | omega | ring
  have hz (i : ℤ) : powers a i*(geom ha).mass (j-i) = 0 := by
    change powers a i * geoMass a (j-i) = 0
    unfold powers geoMass
    split_ifs <;> first | omega | ring
  simp only [hz,tsum_zero]
  simp only [D,geom,geoMass,if_neg hj,mul_zero]

theorem geom_rev_label (ha : a ∈ Set.Ioo 0 1) :
    conv (-rev (powers a)) (geom ha).flip.mass = D (geom ha).flip.mass := by
  change conv (-rev (powers a)) (rev (geom ha).mass) = D (rev (geom ha).mass)
  rw [neg_conv,rev_conv,geom_label,rev_D]
end Laurent

end
end HeatKernel.FirstFoot
