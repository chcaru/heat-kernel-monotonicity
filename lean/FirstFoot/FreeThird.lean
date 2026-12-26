/-
The third bank has positive coefficients across the entire open edge.
-/
import FirstFoot.FreeLaw
import FirstFoot.IndexedGaussian
import FirstFoot.MixedSite

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Edge

open IntegerLaw ThetaRows DualHeat Gaussian Wronskians RayCount Laurent Contour Sampling

variable {m : ℕ} {y t : ℝ}

theorem last_positive (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) (k : ℤ) :
    0 < (coefficients m 2 (m+1) ht 0).f y k := by
  have hz : 0 < (1:ℝ)/3 := by norm_num
  have hw : (1:ℝ)/3 < 1 := by norm_num
  obtain ⟨P,hp⟩ := (all_turns hm (rotor_ne hz hw) 2).product (by omega)
    (positive_two _ _ hz (by norm_num))
  obtain ⟨b,hb,he⟩ := product_drop (σ := m+1) hp t ht
  have hh : 0 < (coefficients m 2 (m+1) ht 0).f (1/3) k := by
    rw [he,Pi.smul_apply,smul_eq_mul]
    exact mul_pos hb (product_full _ _ _)
  have hc : ContinuousOn (fun u => (coefficients m 2 (m+1) ht 0).f u k) (Set.Ioo 0 1) :=
    fun u _ => ((coefficients m 2 (m+1) ht 0).deriv k u).continuousAt.continuousWithinAt
  by_contra! h
  obtain ⟨u,hu,he⟩ := isPreconnected_Ioo.intermediate_value
    (Set.mem_Ioo.mpr ⟨hy,hu⟩) (Set.mem_Ioo.mpr ⟨hz,hw⟩) hc
    (show (0:ℝ) ∈ Set.Icc _ _ from ⟨h,hh.le⟩)
  obtain ⟨Q,hq⟩ := two_turn_product hm (rotor_ne hu.1 hu.2) 2
  obtain ⟨v,hv,he'⟩ := (hq t ht).product
  change (coefficients m 2 (m+1+2) ht 0).f u = _ at he'
  rw [coefficient_period] at he'
  dsimp only at he
  rw [he',Pi.smul_apply,smul_eq_mul] at he
  exact mul_ne_zero hv (product_full _ _ _).ne' he

theorem last_product (hm : 0 < m) (hy : 0 < y) (hu : y < 1) :
    ∃ Z : Jets.Path (m+2), Product Z m 2 (m+1) y := by
  obtain ⟨Z,hZ⟩ := two_turn_product hm (rotor_ne hy hu) 2
  refine ⟨Z,product_drop ?_⟩
  intro t ht
  obtain ⟨b,_,he⟩ := (hZ t ht).product
  refine ⟨b,?_,he⟩
  have hp := last_positive hm ht hy hu 0
  change (coefficients m 2 (m+1+2) ht 0).f y = _ at he
  rw [coefficient_period] at he
  rw [he,Pi.smul_apply,smul_eq_mul] at hp
  exact pos_of_mul_pos_left hp (((Z.tail ht).law 0).positive _)

end Edge

end
end HeatKernel.FirstFoot
