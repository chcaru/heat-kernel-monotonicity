/-
A quantitative bound for two independently chosen angles. The
phase integrals are controlled by the strict velocity excess of
the first center.
-/
import FirstFoot.PhaseIntegral

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

variable {slot : ℕ}

open MeasureTheory Set
open scoped Interval

open Circle

namespace Motion

variable {n m : ℕ} (M : Motion n (slot+1)) {T θ φ : ℝ} {Y : ℤ → ℝ}

theorem sides (ht : 0 < T) (hy : OrderedLift m T Y) (hf : Folded m Y 1) :
    ∃ r ∈ Set.Icc 0 T, ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T),
      Sides T (M.halfGap T) r t (count Y 1 (M.first T) t) (count (M.chart.X T) 1 (M.first T) t) := by
  obtain ⟨r,hr,h⟩ := Count.cut hy hf ht (M.first T)
  refine ⟨r,hr,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht'
  have hmem : t ∈ Set.Icc 0 T := ⟨ht'.1.le,ht'.2⟩
  obtain ⟨hl,hs⟩ := M.lower_count ht ht'.1.le
  exact ⟨hmem,(h t hmem).1,(h t hmem).2,hl,hs⟩

theorem phase_bound (ht : 0 < T) (hy : OrderedLift m T Y) (hf : Folded m Y 1)
    {g H : ℤ → ℝ} (hg : Field signedBose (M.chart.X T) (correction g))
    (hd : ∀ i, M.chart.v T i/2 = g i+M.turn.val-H i)
    (hh : ∀ i, TiltMean Y (M.chart.X T i) (H i))
    (hθ : θ ∈ Set.Ioo 0 π) (hφ : φ ∈ Set.Ioo 0 π) :
    0 ≤ centeredPhase (M.chart.X T) (M.first T) φ ∧
    centeredPhase Y (M.first T) θ / sin θ +
      centeredPhase (M.chart.X T) (M.first T) φ / sin φ ≤
        (2*M.turn.val-pairCenter (M.chart.v T) 1 1) / (2*cosh (M.halfGap T)) ∧
    (2*M.turn.val-pairCenter (M.chart.v T) 1 1) / (2*cosh (M.halfGap T)) < 0 := by
  obtain ⟨r,hr,hs⟩ := M.sides ht hy hf
  have hu := valid_cos (Set.Ioo_subset_Ico_self hθ)
  have hv := valid_cos (Set.Ioo_subset_Ico_self hφ)
  obtain ⟨hi,he⟩ := Count.fold_regular ht hy (by norm_num) le_rfl hu
    (M.upper_eval (hh 0) (hh 1)).1
  obtain ⟨hj,hj'⟩ := Count.fold_regular ht (M.chart_row T ht).toOrderedLift le_rfl (by norm_num) hv
    (M.corrected_eval ht hg).1
  have heq := M.normal_eq ht hy hg hd hh
  have hn : 2*M.turn.val-pairCenter (M.chart.v T) 1 1 < 0 := sub_neg.mpr (M.chart_speed ht)
  have hd' := heq.trans_lt (mul_neg_of_pos_of_neg (by norm_num) hn)
  have h := transfer_bound ht (M.halfGap_mem ht) hr hu hv hs hi hj hd'
  have h' := (sign_transfer ht (M.halfGap_mem ht) hr hu hv hs hi hj hd').1
  rw [heq,mul_div_assoc] at h
  have hsθ := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hsφ := sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
  unfold centeredPhase
  rw [← he,← hj']
  refine ⟨mul_nonneg (by positivity) (mul_nonneg (by norm_num) h'),?_,
    div_neg_of_neg_of_pos hn (by positivity)⟩
  rw [show ∀ x : ℝ, sin θ/4*(2*x)/sin θ = x/2 by intro x; field_simp; ring,
      show ∀ x : ℝ, sin φ/4*(2*x)/sin φ = x/2 by intro x; field_simp; ring]
  linarith only [h]

end Motion

end
end HeatKernel.FirstFoot
