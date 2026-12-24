/-
Velocity growth over translates and simultaneous bounds on a fundamental interval.
-/
import FirstFoot.MixedTrace

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Mixed

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {m : ℕ} {Y : Jets.Path m} {s t : ℝ}

theorem Common.smooth (h : Common Y) (ht : 0 < t) (hm : 0 < m) (i : ℤ) :
    ContinuousAt (fun u => Y.v u i) t := by
  obtain ⟨X,hX⟩ := product_exists hm (y := 1/3) (by norm_num) (by norm_num)
  have hA : Products X (1/3) (bank m m (1/3) 1) (upper m (1/3)) := by
    simpa only [Nat.cast_one,one_mul,upper] using! hX.rays (τ := m+1) (.inl rfl)
  exact ((Wronskians.lower hm hA h).coupled.dynamics (by norm_num) i ht).2.continuousAt

theorem positions (Y : Jets.Path m) (hs : 0 < s) (i : ℤ) :
    Y.X s i = Y.X s (i%m) + ↑(i/m)*(2*s) := by
  rw [← (Y.row s hs).shift_int,Int.emod_add_ediv_mul]

theorem speeds (Y : Jets.Path m) (hs : 0 < s) (i : ℤ) :
    Y.v s i = Y.v s (i%m) + ↑(i/m)*2 := by
  apply (Y.velocity i s hs).unique
  have hd := (Y.velocity (i%m) s hs).fun_add
    (((hasDerivAt_id' s).const_mul 2).const_mul (↑(i/m) : ℝ))
  rw [mul_one] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hs] with u hu
  exact positions Y hu i

theorem Common.cells (h : Common Y) (ht : 0 < t) (hm : 0 < m) (a : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ s in 𝓝 t, ∀ i ∈ labels m,
      |Y.X s i - Y.X a i| ≤ K ∧ |Y.v s i| ≤ K := by
  let f (i : ℤ) (s : ℝ) := |Y.X s i - Y.X a i| + |Y.v s i|
  let K := (∑ i ∈ labels m, f i t) + 1
  have hf (i : ℤ) : 0 ≤ f i t := by unfold f; positivity
  refine ⟨K,by unfold K; exact add_nonneg (sum_nonneg (fun i _ => hf i)) zero_le_one,?_⟩
  apply (labels m).eventually_all.mpr
  intro i hi
  have hc : ContinuousAt (f i) t :=
    ((Y.velocity i t ht).continuousAt.sub_const _).abs.add (h.smooth ht hm i).abs
  have hk : f i t < K := lt_add_of_le_of_pos (single_le_sum (fun j _ => hf j) hi) one_pos
  filter_upwards [hc.eventually (gt_mem_nhds hk)] with s hs
  exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans hs.le,
    (le_add_of_nonneg_left (abs_nonneg _)).trans hs.le⟩

end Mixed

end
end HeatKernel.FirstFoot
