/-
Changing the reference exponent by one full period shifts the winding law by exactly m.
-/
import FirstFoot.IntegerCDF

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Edge

open IntegerLaw ThetaRows DualHeat Gaussian Wronskians RayCount Laurent Contour Sampling

variable {m : ℕ} {j k : ℤ} {t y : ℝ}

variable {q : IntegerLaw}

theorem LawZ.up (h : LawZ m j t y (coeff m t) q)
    (hm : 0 < m) (ht : 0 < t) (hy : y ∈ Set.Ioo (0:ℝ) 1) :
    LawZ m (j+↑(m+1:ℕ)) t y (coeff m t) (q.shift m) := by
  obtain ⟨Y,hY,he⟩ := h
  refine ⟨Y,hY,fun i => ?_⟩
  rw [q.cdf_shift]
  apply (he (i-m)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hy] with u hu
  have hv := tailZ_period hm ht hu.1 hu.2 j (Y (i-m))
  rw [← hY.1.shift,sub_add_cancel] at hv
  exact hv

theorem LawZ.down (h : LawZ m (j+↑(m+1:ℕ)) t y (coeff m t) q)
    (hm : 0 < m) (ht : 0 < t) (hy : y ∈ Set.Ioo (0:ℝ) 1) :
    LawZ m j t y (coeff m t) (q.shift (-(m:ℤ))) := by
  obtain ⟨Y,hY,he⟩ := h
  refine ⟨Y,hY,fun i => ?_⟩
  rw [q.cdf_shift,sub_neg_eq_add]
  apply (he (i+m)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hy] with u hu
  rw [hY.1.shift,tailZ_period hm ht hu.1 hu.2]

theorem cycle_law (hm : 0 < m) (ht : 0 < t) (hy : y ∈ Set.Ioo (0:ℝ) 1) (j : ℤ) :
    ∃ q, LawZ m j t y (coeff m t) q ∧ q.Full := by
  have descend (p : ℕ) (h : 0 < j+p*↑(m+1:ℕ)) :
      ∃ q, LawZ m j t y (coeff m t) q ∧ q.Full := by
    induction p generalizing j with
    | zero =>
      simp only [Nat.cast_zero,zero_mul,add_zero] at h
      lift j to ℕ using h.le
      have hj : 0 < j := by omega
      obtain ⟨he,_,hf⟩ := all_turn_cdf hm hj ht hy (represents_self m t)
      exact ⟨_,(lawZ_nat j).mpr he,hf⟩
    | succ p ih =>
      rw [Nat.cast_succ,add_mul,one_mul,add_comm _ (↑(m+1:ℕ):ℤ),← add_assoc] at h
      obtain ⟨q,hq,hf⟩ := ih _ h
      exact ⟨_,hq.down hm ht hy,hf.shift _⟩
  refine descend (j.natAbs+1) ?_
  have h := le_mul_of_one_le_right (show (0:ℤ) ≤ ↑(j.natAbs+1:ℕ) by omega)
    (show (1:ℤ) ≤ ↑(m+1:ℕ) by omega)
  omega

end Edge

end
end HeatKernel.FirstFoot
