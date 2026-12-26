/-
The angle comparison at the selected pair. The lower row needs reflection
order about 1/2 and all its centers about -1/2 strictly below the tilt.
-/
import FirstFoot.PhaseBound
import FirstFoot.Reciprocal
import FirstFoot.ProductPhase

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

variable {slot : ℕ}

open MeasureTheory Set
open scoped Interval


theorem negative_sine {θ z : ℝ} (hθ : θ ∈ Set.Ioo 0 π) (hz : -θ < z) (hz' : z < 0) :
    sin z < 0 := by
  have h := sin_pos_of_pos_of_lt_pi (neg_pos.mpr hz') (show -z < π by linarith [hθ.2])
  rwa [sin_neg,neg_pos] at h

theorem OrderedLift.phase_above {n : ℕ} {T c θ : ℝ} {X : ℤ → ℝ}
    (hr : OrderedLift n T X) (ht : 0 < T) (hθ : θ ∈ Set.Ioo 0 π)
    (hc : ∀ i, pairCenter X (-1) i < c) :
    -θ < centeredPhase X c θ := by
  have hs := hr.phase_sum ht c hθ
  have he := hs.add ((reverseLabel (-1)).hasSum_iff.mpr hs)
  have hq := (hasSum_ite_eq (0:ℤ) (-θ)).add (hasSum_ite_eq (-1:ℤ) (-θ))
  have hp (i : ℤ) :
      (if i = 0 then -θ else 0)+(if i = -1 then -θ else 0) <
        angleTerm X c θ i + angleTerm X c θ (-1-i) := by
    have hh := hc i
    unfold pairCenter at hh
    have hu := Atom.strict hθ (show -(c-X i) < c-X (-1-i) by linarith only [hh])
    unfold angleTerm
    split_ifs <;> first | omega | linarith only [hu,Atom.refl hθ (c-X i)]
  have hl := hasSum_lt (i := 0) (fun i => (hp i).le) (hp 0) hq he
  linarith only [hl]

namespace Motion

variable {n m : ℕ} (M : Motion n (slot+1)) (Y : Trajectory m) {T θ : ℝ}

theorem original_center (T : ℝ) :
    M.first T = pairCenter (M.X T) (2*↑(slot+1:ℕ)-1) ↑(slot+1:ℕ) := by
  rw [first,M.chart_X,localX,slide_center,
    show 1+(slot:ℤ)=↑(slot+1:ℕ) by omega,
    show 1+2*(slot:ℤ)=2*↑(slot+1:ℕ)-1 by omega]

theorem first_pos (ht : 0 < T) : 0 < M.first T := by
  rw [M.original_center]
  exact (mul_pos (mul_pos (by norm_num) M.turn.pos) ht).trans (M.edge_position ht)

theorem indexed_angles (ht : 0 < T) (hf : Folded m (Y.X T) 1)
    (hc : ∀ i, pairCenter (Y.X T) (-1) i < M.first T)
    {g H : ℤ → ℝ} (hg : Field signedBose (M.chart.X T) (correction g))
    (hd : ∀ i, M.chart.v T i/2 = g i+M.turn.val-H i)
    (hh : ∀ i, TiltMean (Y.X T) (M.chart.X T i) (H i))
    (hθ : θ ∈ Set.Ioo 0 π) :
    -θ < centeredPhase (Y.X T) (M.first T) θ ∧
    centeredPhase (Y.X T) (M.first T) θ ≤ centeredPhase (Y.X T) (M.first T) θ +
      centeredPhase (M.chart.X T) (M.first T) (π-θ) ∧
    centeredPhase (Y.X T) (M.first T) θ + centeredPhase (M.chart.X T) (M.first T) (π-θ) < 0 := by
  have hr := Y.row T ht
  have hφ : π-θ ∈ Set.Ioo 0 π := ⟨by linarith [hθ.2],by linarith [hθ.1]⟩
  obtain ⟨hl,hu,hs⟩ := M.phase_bound ht hr hf hg hd hh hθ hφ
  refine ⟨?_,le_add_of_nonneg_right hl,?_⟩
  · exact hr.phase_above ht hθ hc
  rw [sin_pi_sub,← add_div] at hu
  simpa using (div_lt_iff₀ (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)).mp (hu.trans_lt hs)

theorem indexed_signs (ht : 0 < T) (hf : Folded m (Y.X T) 1)
    (hc : ∀ i, pairCenter (Y.X T) (-1) i < M.first T)
    {g H : ℤ → ℝ} (hg : Field signedBose (M.chart.X T) (correction g))
    (hd : ∀ i, M.chart.v T i/2 = g i+M.turn.val-H i)
    (hh : ∀ i, TiltMean (Y.X T) (M.chart.X T i) (H i))
    (hθ : θ ∈ Set.Ioo 0 π) :
    sin (centeredPhase (Y.X T) (M.first T) θ) < 0 ∧
    sin (centeredPhase (Y.X T) (M.first T) θ + centeredPhase (M.chart.X T) (M.first T) (π-θ)) < 0 := by
  obtain ⟨ha,hb,hc⟩ := M.indexed_angles Y ht hf hc hg hd hh hθ
  exact ⟨negative_sine hθ ha (hb.trans_lt hc),negative_sine hθ (ha.trans_le hb) hc⟩

theorem reciprocal_below (M : Motion n) (Y : Trajectory m) (ht : 0 < T)
    (hy : Y.flatEnd) (i : ℤ) :
    pairCenter (Y.X T) (-1) i < M.first T := by
  rw [pairCenter,Y.reciprocal hy ht,add_neg_cancel,zero_div]
  exact M.first_pos ht

theorem angles (M : Motion n) (Y : Trajectory m) (ht : 0 < T) (hm : 3 ≤ m) (hy : Y.flatEnd)
    {g H : ℤ → ℝ} (hg : Field signedBose (M.X T) (correction g))
    (hd : ∀ i, M.v T i/2 = g i+M.turn.val-H i)
    (hh : ∀ i, TiltMean (Y.X T) (M.X T i) (H i))
    (hθ : θ ∈ Set.Ioo 0 π) :
    -θ < centeredPhase (Y.X T) (M.first T) θ ∧
    centeredPhase (Y.X T) (M.first T) θ ≤ centeredPhase (Y.X T) (M.first T) θ +
      centeredPhase (M.X T) (M.first T) (π-θ) ∧
    centeredPhase (Y.X T) (M.first T) θ + centeredPhase (M.X T) (M.first T) (π-θ) < 0 := by
  exact M.indexed_angles Y ht (Y.flat_fold hm hy ht) (M.reciprocal_below Y ht hy) hg hd hh hθ

theorem phase_signs (M : Motion n) (Y : Trajectory m) (ht : 0 < T) (hm : 3 ≤ m) (hy : Y.flatEnd)
    {g H : ℤ → ℝ} (hg : Field signedBose (M.X T) (correction g))
    (hd : ∀ i, M.v T i/2 = g i+M.turn.val-H i)
    (hh : ∀ i, TiltMean (Y.X T) (M.X T i) (H i))
    (hθ : θ ∈ Set.Ioo 0 π) :
    sin (centeredPhase (Y.X T) (M.first T) θ) < 0 ∧
    sin (centeredPhase (Y.X T) (M.first T) θ + centeredPhase (M.X T) (M.first T) (π-θ)) < 0 := by
  exact M.indexed_signs Y ht (Y.flat_fold hm hy ht) (M.reciprocal_below Y ht hy) hg hd hh hθ

end Motion

end
end HeatKernel.FirstFoot
