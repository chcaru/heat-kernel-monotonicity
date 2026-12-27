/-
Relate the normal integrals of the counting functions to the two
tilted means and the two regular parts of the logarithmic field.
-/
import FirstFoot.NormalValues
import FirstFoot.CircleSign

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

variable {slot : ℕ}

open MeasureTheory Set
open scoped Interval

open Circle

namespace Motion

variable {n m : ℕ} (M : Motion n (slot+1)) {Y : ℤ → ℝ} {T : ℝ}

theorem first_sub (T : ℝ) : M.first T-M.halfGap T = M.chart.X T 0 := by
  simp only [first,halfGap,pairCenter,pairRadius,sub_self]
  ring

theorem first_add (T : ℝ) : M.first T+M.halfGap T = M.chart.X T 1 := by
  unfold first halfGap pairCenter pairRadius
  ring

theorem safe_segment (ht : 0 < T) (i : ℤ)
    (hne : M.chart.X T i-M.first T ≠ M.first T-M.chart.X T (1-i))
    (t : ℝ) (h : t ∈ [[M.chart.X T i-M.first T,M.first T-M.chart.X T (1-i)]]) :
    0 < cosh (t+M.halfGap T)+ -1 ∧ 0 < cosh (t-M.halfGap T)+ -1 := by
  have h0 := M.first_sub T
  have h1 := M.first_add T
  have h2 := (M.halfGap_mem ht).1
  have h3 : i ≠ 0 := by
    intro he
    subst i
    rw [sub_zero] at hne
    exact hne (by linarith)
  have h4 : i ≠ 1 := by
    intro he
    subst i
    rw [sub_self] at hne
    exact hne (by linarith)
  apply And.intro <;> apply singular_denom
  all_goals
    rw [Set.mem_uIcc] at h
    rcases lt_or_gt_of_ne h3 with hi|hi
    · have ha := (M.chart_row T ht).strict hi
      have hb := (M.chart_row T ht).strict (show 1 < 1-i by omega)
      rcases h with h|h <;> linarith [h.1,h.2]
    · have ha := (M.chart_row T ht).strict (show 1 < i by omega)
      have hb := (M.chart_row T ht).strict (show 1-i < 0 by omega)
      rcases h with h|h <;> linarith [h.1,h.2]

theorem corrected_eval (ht : 0 < T) {g : ℤ → ℝ}
    (hg : Field signedBose (M.chart.X T) (correction g)) :
    Integrable (fun t => kernelPair (-1) (M.halfGap T) t*count (M.chart.X T) 1 (M.first T) t) ∧
      (∫ t, kernelPair (-1) (M.halfGap T) t*count (M.chart.X T) 1 (M.first T) t) =
        4*(correction g 0+correction g 1) := by
  exact Count.line_eval (by norm_num) le_rfl (M.safe_segment ht) ((hg 0).add (hg 1))
    (Count.shifted_end (M.chart_row T ht).strict (M.first_sub T) (M.first_add T))

theorem upper_eval {H₀ H₁ : ℝ}
    (h0 : TiltMean Y (M.chart.X T 0) H₀) (h1 : TiltMean Y (M.chart.X T 1) H₁) :
    Integrable (fun t => kernelPair 1 (M.halfGap T) t*count Y 1 (M.first T) t) ∧
      (∫ t, kernelPair 1 (M.halfGap T) t*count Y 1 (M.first T) t) = 4*((H₀-1)+(H₁-1)) :=
  Count.tilt_eval (by rw [M.first_sub]; exact h0) (by rw [M.first_add]; exact h1)

theorem upper_normal (ht : 0 < T) (hy : OrderedLift m T Y) {H₀ H₁ : ℝ}
    (h0 : TiltMean Y (M.chart.X T 0) H₀) (h1 : TiltMean Y (M.chart.X T 1) H₁) :
    IntegrableOn (fun t => J T 1 (M.halfGap T) t*count Y 1 (M.first T) t) (Set.Ioc 0 T) ∧
      (∫ t in Set.Ioc 0 T, J T 1 (M.halfGap T) t*count Y 1 (M.first T) t) =
        2*((H₀-1)+(H₁-1)) := by
  obtain ⟨hi,he⟩ := M.upper_eval h0 h1
  obtain ⟨hf,hg⟩ := Count.fold ht hy (kernelPair_even _ _) hi
  have hq : wrapped T (kernelPair 1 (M.halfGap T)) = J T 1 (M.halfGap T) :=
    funext fun t => wrap_pair _ _ _ _ (at_one.sum ht _) (at_one.sum ht _)
  rw [hq] at hf hg
  exact ⟨hf, by linarith only [he,hg]⟩

theorem lower_normal (ht : 0 < T) {g : ℤ → ℝ}
    (hg : Field signedBose (M.chart.X T) (correction g)) :
    IntegrableOn (fun t => J T (-1) (M.halfGap T) t*count (M.chart.X T) 1 (M.first T) t) (Set.Ioc 0 T) ∧
      (∫ t in Set.Ioc 0 T, J T (-1) (M.halfGap T) t*count (M.chart.X T) 1 (M.first T) t) =
        2*(correction g 0+correction g 1) := by
  obtain ⟨hi,he⟩ := M.corrected_eval ht hg
  obtain ⟨hf,hs⟩ := Count.fold ht (M.chart_row T ht).toOrderedLift (kernelPair_even _ _) hi
  have hq : (fun t => wrapped T (kernelPair (-1) (M.halfGap T)) t*count (M.chart.X T) 1 (M.first T) t)
      =ᵐ[volume.restrict (Set.Ioc 0 T)]
      (fun t => J T (-1) (M.halfGap T) t*count (M.chart.X T) 1 (M.first T) t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht'
    obtain ⟨hn,hp⟩ := M.lower_count ht ht'.1.le
    rcases hn.eq_or_lt with hz|hz
    · simp [← hz]
    have ha := hp hz
    have hb := (M.halfGap_mem ht).1
    have hc := ht'.2
    rw [wrap_pair T (-1) (M.halfGap T) t (singular_sum ht (by linarith) (by linarith))
      (singular_sum ht (by linarith) (by linarith))]
  rw [integral_congr_ae hq] at hs
  exact ⟨hf.congr hq,by linarith only [he,hs]⟩

theorem normal_eq (ht : 0 < T) (hy : OrderedLift m T Y) {g H : ℤ → ℝ}
    (hg : Field signedBose (M.chart.X T) (correction g))
    (hd : ∀ i, M.chart.v T i/2 = g i+M.turn.val-H i)
    (hh : ∀ i, TiltMean Y (M.chart.X T i) (H i)) :
    (∫ t in Set.Ioc 0 T, normal T (M.halfGap T) (count Y 1 (M.first T))
      (count (M.chart.X T) 1 (M.first T)) t) =
      2*(2*M.turn.val-pairCenter (M.chart.v T) 1 1) := by
  obtain ⟨hi,he⟩ := M.upper_normal ht hy (hh 0) (hh 1)
  obtain ⟨hj,hf⟩ := M.lower_normal ht hg
  unfold normal
  rw [integral_add hi hj,he,hf]
  norm_num [pairCenter,correction]
  linarith only [hd 0,hd 1]

end Motion

end
end HeatKernel.FirstFoot
