/-
The velocity limit at the collapse time is forced by the center alone.
-/
import FirstFoot.CoolVelocity

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Cooling

variable {n : ℕ} {T S : ℝ} {A : Trajectory n}

def extended (A : Trajectory n) (S t : ℝ) (i : ℤ) :=
  if 0 < t then A.v t i else slope n S i

theorem extends_at (A : Trajectory n) (S : ℝ) (i : ℤ) (ht : 0 < T) :
    (fun s => extended A S s i) =ᶠ[𝓝 T] (fun s => A.v s i) :=
  (eventually_gt_nhds ht).mono fun _ hs => if_pos hs

theorem Center.velocity (hc : Center A S) (i : ℤ) (ht : 0 < T) (hu : 2*T ≤ 1)
    (hh : scale n*(2*T)^4 ≤ 1/n) :
    |A.v T i-slope n S i| ≤ (constant n+64*scale n)*T := by
  have hl : T+T^4 ≤ 2*T := by
    have hp := pow_le_of_le_one ht.le (show T ≤ 1 by linarith) (by decide : 4 ≠ 0)
    linarith
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope
    (fun s => A.X s i) (fun s => A.v s i) (show T < T+T^4 by linarith [pow_pos ht 4])
    (fun s hs => (A.velocity i s (ht.trans_le hs.1)).continuousAt.continuousWithinAt)
    (fun s hs => A.velocity i s (ht.trans hs.1))
  have h1 := speed_change A i ht hu hh hx.1 hx.2.le (hx.2.le.trans hl)
  have h2 := hc.slope_bound i ht hu rfl hl
  rw [abs_sub_comm] at h1
  rw [← he] at h2
  rw [add_mul]
  exact (abs_sub_le _ (A.v x i) _).trans (add_le_add h1 h2)

theorem Center.cont (hc : Center A S) (i : ℤ) :
    ContinuousOn (fun s => extended A S s i) (Set.Ici 0) := by
  intro t ht
  rcases (show 0 ≤ t from ht).eq_or_lt with h|h
  · subst t
    have hn := (A.row 1 one_pos).degree_pos one_pos
    have hz : Tendsto (fun s : ℝ => s) (𝓝[≥] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hh : Tendsto (fun s => scale n*(2*s)^4) (𝓝[≥] (0:ℝ)) (𝓝 0) := by
      simpa using (((hz.const_mul 2).pow 4).const_mul (scale n))
    have hl : Tendsto (fun s => 2*s) (𝓝[≥] (0:ℝ)) (𝓝 0) := by
      simpa using hz.const_mul 2
    rw [ContinuousWithinAt,show extended A S 0 i = slope n S i by simp [extended],
      tendsto_iff_norm_sub_tendsto_zero]
    have hu := hz.const_mul (constant n+64*scale n)
    rw [mul_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [eventually_mem_nhdsWithin,hl.eventually (eventually_lt_nhds one_pos),
      hh.eventually (eventually_lt_nhds (show (0:ℝ) < 1/n by positivity))] with s hs h1 h2
    rcases (show 0 ≤ s from hs).eq_or_lt with he|he
    · simp [← he,extended]
    rw [Real.norm_eq_abs,extended,if_pos he]
    exact hc.velocity i he h1.le h2.le
  exact ((A.accel i t h).continuousAt.congr_of_eventuallyEq
    (extends_at A S i h)).continuousWithinAt

end Cooling

end
end HeatKernel.FirstFoot
