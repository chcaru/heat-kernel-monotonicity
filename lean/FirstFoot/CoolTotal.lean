/-
The center of every trajectory is affine and determined by the terminal slopes.
-/
import FirstFoot.CoolInitial

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Cooling

variable {n : ℕ} {T : ℝ} {X F : ℤ → ℝ}

theorem Row.total (h : Row n T X F) : ∑ i ∈ range n, F i = 0 := by
  have he : ∑ i ∈ range n, F i = -∑ i ∈ range n, F i := by
    simp_rw [← h.arranged]
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← wrapped_neg forceInteraction,neg_sub]
  linarith

def sumX (A : Trajectory n) (t : ℝ) := ∑ i ∈ range n, A.X t i
def sumV (A : Trajectory n) (t : ℝ) := ∑ i ∈ range n, A.v t i

variable (A : Trajectory n)

theorem sum_d (ht : 0 < T) : HasDerivAt (sumX A) (sumV A T) T :=
  HasDerivAt.fun_sum (A := fun i : ℕ => fun s => A.X s i) fun i _ => A.velocity i T ht

theorem sum_dd (ht : 0 < T) : HasDerivAt (sumV A) 0 T := by
  rw [← (of_trajectory A ht).total]
  exact HasDerivAt.fun_sum (A := fun i : ℕ => fun s => A.v s i) fun i _ => A.accel i T ht

theorem constant_speed {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : sumV A s = sumV A t := by
  have h {x y : ℝ} (hx : 0 < x) (he : x < y) : sumV A x = sumV A y := by
    obtain ⟨z,_,hd⟩ := exists_hasDerivAt_eq_slope (sumV A) (fun _ => 0) he
      (fun u hu => (sum_dd A (hx.trans_le hu.1)).continuousAt.continuousWithinAt)
      (fun u hu => sum_dd A (hx.trans hu.1))
    linarith only [(eq_div_iff (sub_pos.mpr he).ne').mp hd]
  rcases lt_trichotomy s t with he|rfl|he
  · exact h hs he
  · rfl
  exact (h ht he).symm

theorem sum_eq (ht : 0 < T) : sumX A T/T = sumV A 1 := by
  have hc : ContinuousOn (sumX A) (Set.Ici 0) :=
    continuousOn_finsetSum _ (fun i _ => A.cont i)
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (sumX A) (sumV A) ht
    (hc.mono Set.Icc_subset_Ici_self) (fun _ h => sum_d A h.1)
  rwa [show sumX A 0 = 0 by simp [sumX,A.zero],sub_zero,sub_zero,
    constant_speed A hz.1 one_pos,eq_comm] at he

theorem center_of_terminal {S : ℝ} {u : ℕ → ℝ}
    (h : ∀ i ∈ range n, Tendsto (fun s => A.X s i/s) atTop (𝓝 (u i)))
    (hs : ∑ i ∈ range n, u i = (n:ℝ)+2*S) : Center A S := by
  have he := tendsto_finsetSum (f := fun i : ℕ => fun s => A.X s i/s) (range n) h
  have hm : Tendsto (fun s => sumX A s/s) atTop (𝓝 (n+2*S)) := by
    simpa only [sumX,← sum_div,hs] using he
  have hh : sumV A 1 = n+2*S := tendsto_nhds_unique_of_eventuallyEq
    tendsto_const_nhds hm ((eventually_gt_atTop 0).mono fun _ ht => (sum_eq A ht).symm)
  intro t ht
  exact (div_eq_iff ht.ne').mp ((sum_eq A ht).trans hh)

end Cooling

end
end HeatKernel.FirstFoot
