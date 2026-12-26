/-
The ratio limit at zero is uniform in the integer winding, even if it varies with time.
-/
import FirstFoot.RotorDifference
import FirstFoot.IndexedProfile

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SlopeLimit

open IntegerLaw ThetaRows DualHeat Gaussian Wronskians RayCount Laurent Contour Sampling

variable {m : ℕ} {a b : ℝ}

theorem increment_zero (k : ℝ → ℤ) (hm : 0 < m) (ha : 0 < a) (hb : b < 1) (hab : a < b) :
    Tendsto (fun t => difference m (k t) t b - difference m (k t) t a)
      (𝓝[>] 0) (𝓝 0) := by
  have hv : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hh := (hv.const_mul 3).mul_const (b-a)
  rw [mul_zero,zero_mul] at hh
  apply squeeze_zero_norm' _ hh
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Real.norm_eq_abs]
  exact increment_bound _ hm ht ha hb hab

theorem angular_ratio (k : ℝ → ℤ) (hm : 0 < m) (ha : 0 < a) (hb : b < 1) (hab : a < b) :
    Tendsto (fun t => edge m t b (k t) / edge m t a (k t))
      (𝓝[>] 0) (𝓝 1) := by
  have ha' := hab.trans hb
  have hb' := ha.trans hab
  have h := (increment_zero k hm ha hb hab).rexp.mul (mass_ratio hm ha ha' hb' hb)
  rw [exp_zero,one_mul] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h₀ := mass_pos hm ht ha ha'
  have h₁ := mass_pos hm ht hb' hb
  rw [difference,difference,exp_sub,exp_sub,exp_sub,exp_log (edge_pos hm ht hb' hb _),
    exp_log (edge_pos hm ht ha ha' _),exp_log h₀,exp_log h₁]
  field_simp

theorem corrected_ratio (j : ℕ) (hm : 0 < m) (ha : 0 < a) (hb : b < 1) (hab : a < b) :
    Tendsto (fun t => Mixed.indexedCorrected m j t b / Mixed.indexedCorrected m j t a)
      (𝓝[>] 0) (𝓝 1) := by
  have hg (u : ℝ) : Tendsto (fun t : ℝ => exp (t*m/(m+1)*(u-j/(m:ℝ))^2)) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun t : ℝ => exp (t*m/(m+1)*(u-j/(m:ℝ))^2)) := by fun_prop
    simpa using (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  have h := ((hg b).div (hg a) one_ne_zero).mul (angular_ratio (fun _ => j) hm ha hb hab)
  rw [div_one,one_mul] at h
  apply h.congr
  intro t
  simp only [Mixed.indexedCorrected,Mixed.indexedProfile,edge,Int.cast_natCast,Pi.div_apply,div_mul_div_comm]

end SlopeLimit

end
end HeatKernel.FirstFoot
