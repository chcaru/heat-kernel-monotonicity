/-
Short-interval estimates for one component of the velocity.
-/
import FirstFoot.CoolCenter

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Cooling

variable {n : ℕ} {T S : ℝ} {A : Trajectory n}

theorem Row.periodic {X F : ℤ → ℝ} (h : Row n T X F) : Function.Periodic F (n:ℤ) := by
  intro i
  rw [← h.arranged,← h.arranged i]
  refine sum_congr rfl fun j _ => ?_
  rw [h.shift i, ← wrapped_shift force T (X j-(X i+2*T))]
  congr 1
  ring

theorem force_bound (A : Trajectory n) (ht : 0 < T) (hl : T ≤ 1)
    (hh : scale n*T^4 ≤ 1/n) (i : ℤ) : |A.F T i| ≤ constant n / T^3 := by
  have h := of_trajectory A ht
  have hp := mem_Ico.mp (mod_mem (k := i) h.pos)
  have he := h.periodic.int_mul (i/n) (i%n)
  simp only [Int.cast_id, show i%n+(i/n)*n=i by rw [Int.emod_def]; ring] at he
  have hu := speed_bound A ht hl hh (i := (i%n).toNat) (by rw [mem_range]; omega)
  rwa [Int.toNat_of_nonneg hp.1,← he] at hu

theorem Center.slope_bound (hc : Center A S) (i : ℤ) (ht : 0 < T) (hu : 2*T ≤ 1)
    {y : ℝ} (hy : y = T+T^4) (hl : y ≤ 2*T) :
    |(A.X y i-A.X T i)/(y-T)-slope n S i| ≤ 64*scale n*T := by
  have hy0 : 0 < y := by rw [hy]; positivity
  have hm : T ≤ 2*T := by linarith
  have hh (z : ℝ) (hz : 0 < z) (hb : z ≤ 2*T) :
      |A.X z i-slope n S i*z| ≤ scale n*(2*T)^5 :=
    (hc.small hz (hb.trans hu) i).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hz.le hb _) (scale_pos n).le)
  have hp : 0 < y-T := by rw [hy,add_sub_cancel_left]; positivity
  rw [div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
  have ha := abs_le.mp (hh y hy0 hl)
  have hb := abs_le.mp (hh T ht hm)
  rw [hy] at ha ⊢
  exact abs_le.mpr ⟨by linarith only [ha.1,hb.2],by linarith only [ha.2,hb.1]⟩

theorem speed_change (A : Trajectory n) (i : ℤ) (ht : 0 < T) (hu : 2*T ≤ 1)
    (hh : scale n*(2*T)^4 ≤ 1/n) {x : ℝ} (hx : T < x) (hl : x ≤ T+T^4) (hx' : x ≤ 2*T) :
    |A.v x i-A.v T i| ≤ constant n*T := by
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope
    (fun s => A.v s i) (fun s => A.F s i) hx
    (fun s hs => (A.accel i s (ht.trans_le hs.1)).continuousAt.continuousWithinAt)
    (fun s hs => A.accel i s (ht.trans hs.1))
  have hz0 := ht.trans hz.1
  have hle := hz.2.le.trans hx'
  have hp := force_bound A hz0 (hle.trans hu) ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hz0.le hle 4) (scale_pos n).le).trans hh) i
  have hc := constant_pos ((A.row T ht).degree_pos ht)
  have hs := sub_pos.mpr hx
  rw [he,abs_div,abs_of_pos hs,div_le_iff₀ hs] at hp
  calc
    _ ≤ _ := hp
    _ ≤ constant n/T^3*T^4 := mul_le_mul
      (div_le_div_of_nonneg_left hc.le (by positivity) (pow_le_pow_left₀ ht.le hz.1.le _))
        (by linarith only [hl]) hs.le (by positivity)
    _ = _ := by field_simp

end Cooling

end
end HeatKernel.FirstFoot
