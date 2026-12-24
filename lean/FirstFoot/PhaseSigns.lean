/-
The two signs in the first-foot argument. The interval for the
unwrapped phase is actually (-θ,0). Reciprocity and both folds
are consequences of the two trajectories.
-/
import FirstFoot.PhaseBound
import FirstFoot.Reciprocal
import FirstFoot.ProductPhase

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

open MeasureTheory Set
open scoped Interval


theorem negative_sine {θ z : ℝ} (hθ : θ ∈ Set.Ioo 0 π) (hz : -θ < z) (hz' : z < 0) :
    sin z < 0 := by
  have h := sin_pos_of_pos_of_lt_pi (neg_pos.mpr hz') (show -z < π by linarith [hθ.2])
  rwa [sin_neg,neg_pos] at h

namespace Motion

variable {n m : ℕ} (M : Motion n) (Y : Trajectory m) {T θ : ℝ}

theorem first_pos (ht : 0 < T) : 0 < M.first T :=
  (mul_pos (mul_pos (by norm_num) (foot_range M.degree).1) ht).trans (M.first_position ht)

theorem angles (ht : 0 < T) (hm : 3 ≤ m) (hy : Y.flatEnd)
    {g H : ℤ → ℝ} (hg : Field signedBose (M.X T) (correction g))
    (hd : ∀ i, M.v T i/2 = g i+foot n-H i)
    (hh : ∀ i, TiltMean (Y.X T) (M.X T i) (H i))
    (hθ : θ ∈ Set.Ioo 0 π) :
    -θ < centeredPhase (Y.X T) (M.first T) θ ∧
    centeredPhase (Y.X T) (M.first T) θ ≤ centeredPhase (Y.X T) (M.first T) θ +
      centeredPhase (M.X T) (M.first T) (π-θ) ∧
    centeredPhase (Y.X T) (M.first T) θ + centeredPhase (M.X T) (M.first T) (π-θ) < 0 := by
  have hr := Y.row T ht
  have hφ : π-θ ∈ Set.Ioo 0 π := ⟨by linarith [hθ.2],by linarith [hθ.1]⟩
  obtain ⟨hl,hu,hs⟩ := M.phase_bound ht hr (Y.flat_fold hm hy ht) hg hd hh hθ hφ
  refine ⟨?_,le_add_of_nonneg_right hl,?_⟩
  · rw [← hr.phase_zero ht (Y.reciprocal hy ht) hθ]
    exact hr.phase_strict ht hθ (M.first_pos ht)
  rw [sin_pi_sub,← add_div] at hu
  simpa using (div_lt_iff₀ (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)).mp (hu.trans_lt hs)

theorem phase_signs (ht : 0 < T) (hm : 3 ≤ m) (hy : Y.flatEnd)
    {g H : ℤ → ℝ} (hg : Field signedBose (M.X T) (correction g))
    (hd : ∀ i, M.v T i/2 = g i+foot n-H i)
    (hh : ∀ i, TiltMean (Y.X T) (M.X T i) (H i))
    (hθ : θ ∈ Set.Ioo 0 π) :
    sin (centeredPhase (Y.X T) (M.first T) θ) < 0 ∧
    sin (centeredPhase (Y.X T) (M.first T) θ + centeredPhase (M.X T) (M.first T) (π-θ)) < 0 := by
  obtain ⟨ha,hb,hc⟩ := M.angles Y ht hm hy hg hd hh hθ
  exact ⟨negative_sine hθ ha (hb.trans_lt hc),negative_sine hθ (ha.trans_le hb) hc⟩

end Motion

end
end HeatKernel.FirstFoot
