/-
Extract the leading amplitude and its logarithmic derivative at an individual prescribed winding.
-/
import FirstFoot.SliceScore

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SliceLimit

open Gaussian Wronskians Laurent Contour Terminal

variable {d j : ℕ} {y t : ℝ}

theorem score_anti {m : ℕ} (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) :
    Antitone (score m y t) := by
  intro i k h
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  have hf := SlopeLimit.level_bound hm ht hy hu h
  have hh : (0:ℝ) ≤ k-i := sub_nonneg.mpr (by exact_mod_cast h.le)
  exact add_le_add_left (sub_nonneg.mp ((mul_nonneg hh
    (SlopeLimit.rate_pos (Nat.succ_pos m) ht).le).trans hf)) _

theorem term_limit (hm : 0 < d+j) (hy : 0 < y) (hu : y < 1) :
    Tendsto (fun t => term d j y t j) atTop (𝓝 (leading d j y)) := by
  have h (s : ℝ) := total_limit d j s hy hu
  have hl := (((h 0).const_mul 3).sub (h 2)).sub (h (-2))
  rw [show 3*leading d j y-leading d j y-leading d j y = leading d j y by ring] at hl
  have hh : ∀ᶠ t in atTop, 3*total d j y 0 t - total d j y 2 t - total d j y (-2) t ≤
      term d j y t j ∧ term d j y t j ≤ total d j y 0 t := by
    filter_upwards [term_pos hm hy hu,eventually_gt_atTop (0:ℝ)] with t hp ht
    exact isolate (fun i => (hp i).le) j (F := fun s => total d j y s t)
      (fun s => total_sum d j s y ht)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl (h 0)
    (hh.mono fun _ h => h.1) (hh.mono fun _ h => h.2)

theorem contrast_limit {f : ℝ → ℝ → ℝ} {u : ℝ}
    (h : ∀ s, Tendsto (f s) atTop (𝓝 u)) (s : ℝ) :
    Tendsto (fun t => 2*f 0 t - f s t) atTop (𝓝 u) := by
  simpa only [show 2*u-u=u by ring] using ((h 0).const_mul 2).sub (h s)

theorem score_limit (hm : 0 < d+j) (hy : 0 < y) (hu : y < 1) :
    Tendsto (fun t => score (d+j) y t j) atTop (𝓝 (rate d j y)) := by
  let F (s t : ℝ) := 2*total d j y 0 t - total d j y s t
  let G (s t : ℝ) := 2*tangent d j y 0 t - tangent d j y s t
  have hp := leading_pos d j hy hu
  have hf (s : ℝ) : Tendsto (F s) atTop (𝓝 (leading d j y)) :=
    contrast_limit (fun r => total_limit d j r hy hu) s
  have hg (s : ℝ) : Tendsto (G s) atTop (𝓝 (leading d j y*rate d j y)) :=
    contrast_limit (fun r => tangent_limit' d j r hy hu) s
  have hv (s : ℝ) : Tendsto (fun t => G s t/F s t) atTop (𝓝 (rate d j y)) := by
    simpa only [mul_div_cancel_left₀ _ hp.ne'] using! (hg s).div (hf s) hp.ne'
  have hh : ∀ᶠ t in atTop, G (-2) t ≤ score (d+j) y t j * F (-2) t ∧
      score (d+j) y t j * F 2 t ≤ G 2 t := by
    filter_upwards [term_pos hm hy hu,eventually_gt_atTop (0:ℝ)] with t hp' ht
    exact compare_score (fun k => (hp' k).le) (score_anti hm ht hy hu) j
      (F := fun s => total d j y s t) (G := fun s => tangent d j y s t)
      (fun s => total_sum d j s y ht) (fun s => tangent_sum s hm ht hy hu)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hv (-2)) (hv 2) ?_ ?_
  · filter_upwards [hh,(hf (-2)).eventually (lt_mem_nhds hp)] with t he ht
    exact (div_le_iff₀ ht).mpr he.1
  filter_upwards [hh,(hf 2).eventually (lt_mem_nhds hp)] with t he ht
  exact (le_div_iff₀ ht).mpr he.2

end SliceLimit

end
end HeatKernel.FirstFoot
