/-
Coefficient signs for one freely varying turn, all the way across the edge.
-/
import FirstFoot.EdgeSupport

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Edge

open IntegerLaw ThetaRows DualHeat Gaussian Wronskians RayCount Laurent Contour Sampling

variable {m : ℕ} {t y : ℝ}

theorem middle_sign (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) (k : ℤ) :
    (middle m ht y k) ≠ 0 := by
  obtain ⟨P,hp⟩ := two_turn_product hm (rotor_ne hy hu) 1
  obtain ⟨b,hb,he⟩ := (hp t ht).product
  change (coefficients m 1 (m+2) ht 0).f y = _ at he
  rw [coefficient_period] at he
  change (coefficients m 1 m ht 0).f y k ≠ 0
  rw [he,Pi.smul_apply,smul_eq_mul]
  exact mul_ne_zero hb (product_full _ _ _).ne'

theorem middle_positive (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) (k : ℤ) :
    0 < middle m ht y k := by
  have hz : 0 < (1:ℝ)/3 := by norm_num
  have hw : (1:ℝ)/3 < 1 := by norm_num
  obtain ⟨P,hp⟩ := (all_turns hm (rotor_ne hz hw) 1).product (by omega)
    (positive_one _ _ hz (by norm_num))
  obtain ⟨b,hb,he⟩ := product_drop (σ := m) hp t ht
  have hh : 0 < middle m ht (1/3) k := by
    rw [middle,he,Pi.smul_apply,smul_eq_mul]
    exact mul_pos hb (product_full _ _ _)
  have hc : ContinuousOn (fun u => middle m ht u k) (Set.Ioo 0 1) := fun u _ =>
    ((coefficients m 1 m ht 0).deriv k u).continuousAt.continuousWithinAt
  by_contra! h
  obtain ⟨u,hu,he⟩ := isPreconnected_Ioo.intermediate_value
    (Set.mem_Ioo.mpr ⟨hy,hu⟩) (Set.mem_Ioo.mpr ⟨hz,hw⟩) hc
    (show (0:ℝ) ∈ Set.Icc _ _ from ⟨h,hh.le⟩)
  exact middle_sign hm ht hu.1 hu.2 k he

end Edge

end
end HeatKernel.FirstFoot
