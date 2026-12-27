/-
The geometric law on the nonnegative integers. No truncation of the support.
-/
import FirstFoot.Likelihood
import FirstFoot.MomentSize
import Mathlib.Analysis.SpecificLimits.Normed

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace IntegerLaw

def geoMass (a : ℝ) (i : ℤ) := if 0 ≤ i then (1-a)*a^i.toNat else 0
variable {a b : ℝ}

theorem geo_eval {w : ℤ → ℝ} {L : ℝ}
    (hs : HasSum (fun n : ℕ => (1-a)*a^n*w n) L) :
    HasSum (fun i : ℤ => geoMass a i*w i) L := by
  rw [← add_zero L]
  apply HasSum.of_nat_of_neg_add_one
  · simpa [geoMass] using hs
  refine hasSum_zero.congr_fun fun n => ?_
  rw [geoMass,if_neg (by omega),zero_mul]

theorem geo_total (ha : a ∈ Set.Ioo 0 1) : HasSum (geoMass a) 1 := by
  have h0 := (sub_pos.mpr ha.2).ne'
  have he := (hasSum_geometric_of_lt_one ha.1.le ha.2).mul_left (1-a)
  rw [mul_inv_cancel₀ h0] at he
  simpa only [mul_one] using geo_eval (a := a) (w := fun _ => 1) (L := 1) (by simpa)

theorem geo_mean (ha : a ∈ Set.Ioo 0 1) :
    HasSum (fun j : ℤ => j*geoMass a j) (a/(1-a)) := by
  have h0 := sub_pos.mpr ha.2
  have he := (hasSum_coe_mul_geometric_of_norm_lt_one
    (show ‖a‖ < 1 by rw [Real.norm_eq_abs,abs_of_pos ha.1]; exact ha.2)).mul_left (1-a)
  rw [show (1-a)*(a/(1-a)^2) = a/(1-a) by field_simp] at he
  have hv : HasSum (fun j => geoMass a j * (j:ℝ)) (a/(1-a)) := by
    refine geo_eval (he.congr_fun fun n => ?_)
    push_cast
    ring
  exact hv.congr_fun fun j => mul_comm _ _

def geom (ha : a ∈ Set.Ioo 0 1) : IntegerLaw where
  mass := geoMass a
  positive i := by
    rw [geoMass]
    split
    · exact mul_nonneg (sub_nonneg.mpr ha.2.le) (pow_nonneg ha.1.le _)
    exact le_rfl
  probability := geo_total ha
  integrable := (geo_mean ha).summable

theorem geom_zero (ha : a ∈ Set.Ioo 0 1) : 0 < (geom ha).mass 0 := by
  simpa [geom,geoMass] using ha.2

theorem size_geom (ha : a ∈ Set.Ioo 0 1) : (geom ha).size = a/(1-a) := by
  refine (geom ha).size_sum.unique ((geo_mean ha).congr_fun fun j => ?_)
  by_cases h : 0 ≤ j
  · rw [abs_of_nonneg (show 0 ≤ (j:ℝ) by exact_mod_cast h)]
    rfl
  simp [geom,geoMass,h]

theorem pf_geom (ha : a ∈ Set.Ioo 0 1) : PF (geom ha) := by
  intro k l hkl i j hij
  dsimp only
  by_cases h : 0 ≤ i-l
  · apply le_of_eq
    simp only [geom,geoMass,if_pos h,if_pos (show 0 ≤ j-l by omega),
      if_pos (show 0 ≤ j-k by omega),if_pos (show 0 ≤ i-k by omega)]
    rw [mul_mul_mul_comm,mul_mul_mul_comm (1-a) _ (1-a) _,← pow_add,← pow_add,
      show (j-k).toNat+(i-l).toNat = (i-k).toNat+(j-l).toNat by omega]
  rw [show (geom ha).mass (i-l) = 0 by simp only [geom,geoMass,if_neg h],mul_zero]
  exact mul_nonneg ((geom ha).positive _) ((geom ha).positive _)

theorem match_geom (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) (hab : a ≤ b) :
    Matched (geom ha) (geom hb) := by
  refine ⟨pf_geom ha,pf_geom hb,?_⟩
  intro i j hij
  by_cases h : 0 ≤ i
  · simp only [geom,geoMass,if_pos h, if_pos (show 0 ≤ j by omega)]
    rw [mul_mul_mul_comm,mul_mul_mul_comm (1-a) _ (1-b) _]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sub_nonneg.mpr ha.2.le) (sub_nonneg.mpr hb.2.le))
    have he := pow_le_pow_left₀ ha.1.le hab (j.toNat-i.toNat)
    have he' := mul_le_mul_of_nonneg_left he
      (mul_nonneg (pow_nonneg ha.1.le i.toNat) (pow_nonneg hb.1.le i.toNat))
    rw [show j.toNat = i.toNat + (j.toNat-i.toNat) by omega,pow_add,pow_add]
    linarith only [he']
  simp [geom,geoMass,h]

end IntegerLaw

end
end HeatKernel.FirstFoot
