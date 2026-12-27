/-
Law and strict mean from the coefficients in a centered chart, using vacancies in the CDF.
-/
import FirstFoot.SlideDeficit
import FirstFoot.WindingDerivative
import FirstFoot.CumulativeMix

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Motion

open MeasureTheory
variable {n p m r : ℕ} (M : Motion n (p+1)) (Y : Trajectory m) (Z : Trajectory r)
    {T : ℝ} (ht : 0 < T)
    (hf : Folded m (Y.X T) 1)
    (hc : ∀ i, pairCenter (Y.X T) (-1) i < M.first T)
    (hz : Adjacent M.turn.val M.chart Z)
    {g : ℤ → ℝ}
    (hg : Field signedBose (M.chart.X T) (correction g))
    (hd : ∀ i, M.chart.v T i/2 = g i + M.turn.val - (M.tilts Y ht i).mean)
include hf hc hz hg hd

theorem indexed_minor {B : ℤ → ℝ} {a : ℝ}
    (hw : M.MinorIdentity Y Z ht B a)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {x θ : Ω → ℝ}
    (hx : ∀ᵐ z ∂μ, M.leftEnd T ≤ x z ∧ x z ≤ M.chart.X T 1)
    (ha : ArcWeights (M.chart.X T) (M.weights T B) μ x θ) :
    ∃ q : IntegerLaw, q.cdf = M.pinned Y ht B ∧ q.Full ∧ q.mean < 1 := by
  obtain ⟨hH,hV⟩ := M.conditional_at Y Z ht hf hc hz hg hd
  let q := hw.law hg hd ha.nonneg
  have he : q.cdf = M.pinned Y ht B := hw.recover hg hd ha.nonneg
  have hmix : CumulativeMix (Y.X T) (M.chart.X T) q (M.emptyAt Y Z ht) (M.eta Y Z ht a)
      (M.weights T B) := ⟨ha.nonneg,fun j => by rw [he]; exact hw.cdf j⟩
  refine ⟨q,he,hw.full hg hd ha.nonneg,?_⟩
  refine M.local_mean (μ := μ) (x := x) (θ := θ) ht ?_ ?_ (hmix.weighted (Y.row T ht) ht (M.vacancy_sum Y Z ht))
    (hw.regular hg) hw.total ?_ ?_ (M.eta_pos Y Z ht hw.scale) (sub_neg.mpr hH)
    (sub_pos.mpr hV)
  · rw [← M.chart_X]; exact hg
  · intro i; rw [← M.chart_v]; exact hd i
  · rw [← M.chart_X]; exact ha
  · rw [← M.chart_X]; exact hx

end Motion

end
end HeatKernel.FirstFoot
