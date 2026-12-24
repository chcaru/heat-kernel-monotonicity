/-
From the hypotheses on the zeros, block sums and periodic kernels to (27).
The second comparison in (29) need not hold for i = 0. We keep that
possibility in the theorem and pay for its full effect using Lemma 8.1.
-/
import FirstFoot.Geometry
import FirstFoot.KernelRatio

open Finset Real
namespace HeatKernel.FirstFoot

/-- Properties of the periodized kernel isolated in Lemma 5.1. -/
structure RatioKernel (T : ℝ) (K : ℝ → ℝ) : Prop extends Circular T K where
  strict : StrictAntiOn K (Set.Icc 0 T)
  ratio : ∀ a b c, 0 ≤ a → a < b → b < c → c ≤ T →
    (K b-K c)/(K a-K b) ≤ (lineKernel b-lineKernel c)/(lineKernel a-lineKernel b)

/-- Bounds needed only for the short configuration in (30). -/
structure ShortControl (S L : ℝ) (b : ℕ → ℝ) : Prop extends GapBounds S L where
  inner : √(stiffness L / 12) * (L-S) ≤ b 1
  pair : b 0 + b 3 ≤ 3/16 * (cosh (S/2) / sinh (S/2))

variable {n : ℕ} {T x : ℝ} {K : ℝ → ℝ} {X b : ℕ → ℝ}

private theorem cost {S L a : ℝ} (hk : RatioKernel T K)
    (hc : ShortControl S L b) (hpos : 0 ≤ b 0 + b 3)
    (ha : 0 ≤ a) (hw : a < (L-S)/2) (ht : L ≤ T) :
    (b 0+b 3) * (K (S+a)-K (L-a)) ≤ b 1 * (K a-K (S+a)) := by
  have hs := hc.pos
  have hd : 0 < L-S := by linarith
  have hab : a < S+a := by linarith
  have hbc : S+a < L-a := by linarith
  have hct : L-a ≤ T := by linarith
  have hk1 : K (S+a) < K a :=
    hk.strict ⟨ha, by linarith⟩ ⟨by linarith, by linarith⟩ hab
  have hq := (hk.ratio a _ _ ha hab hbc hct).trans (hc.toGapBounds.line_ratio ha hw.le)
  have hv := hc.toGapBounds.margin hc.pair
  have hprod : (b 0+b 3) * (17/8*(L-S)/sinh S) ≤ b 1 := by
    refine le_trans ?_ hc.inner
    rw [← mul_div_assoc, div_le_iff₀ (Real.sinh_pos_iff.mpr hs)]
    linarith only [mul_le_mul_of_nonneg_right hv.le hd.le]
  have hz := (mul_le_mul_of_nonneg_left hq hpos).trans hprod
  rwa [← mul_div_assoc, div_le_iff₀ (sub_pos.mpr hk1)] at hz

theorem BlockSigns.four (hb : BlockSigns 4 b) {A : ℕ → ℝ}
    (h03 : A 3 ≤ A 0)
    (hc : (b 0+b 3) * (A 2-A 0) ≤ b 1 * (A 1-A 2)) :
    0 ≤ ∑ i ∈ range 4, A i * b i := by
  have ht := hb.total
  have h0 := hb.upper 0 3 rfl (by decide)
  rw [← range_eq_Ico] at h0
  simp only [sum_range_succ, sum_range_zero, zero_add] at ht h0 ⊢
  have h3 : b 3 ≤ 0 := by linarith
  linarith only [hc, mul_nonneg_of_nonpos_of_nonpos h3 (sub_nonpos.mpr h03),
    congrArg (fun y => A 2 * y) ht]

theorem BlockSigns.pair_nonneg (hb : BlockSigns 4 b) : 0 ≤ b 0 + b 3 := by
  have ht := hb.total
  have h1 := hb.lower 1 3 rfl (by decide)
  rw [sum_Ico_eq_sub b (by decide : 1 ≤ 3)] at h1
  simp only [sum_range_succ, sum_range_zero, zero_add] at ht h1
  linarith

theorem Sites.short (hs : Sites 4 T X) (hx : InStrip 4 T X x)
    (hk : RatioKernel T K) (hb : BlockSigns 4 b)
    (hm : X 0 + X 2 < 2*x) (hc : ShortControl (X 2-X 1) (X 1-X 0) b) :
    0 ≤ ∑ i ∈ range 4, K (X i - x) * b i := by
  have h03 := hs.first hx hk.toCircular 0 3 rfl (by decide)
  refine hb.four (A := fun i => K (X i-x)) h03 ?_
  have h34 : X 3 < X 4 := hs.lt (by decide) (by decide)
  have h12 : X 1 < X 2 := hs.lt (by decide) (by decide)
  have h13 := hs.gap
  change X 1 - X 0 ≤ X 3 - X 2 at h13
  have ht : X 1 - X 0 ≤ T := by linarith [hs.period]
  have hv := cost hk hc hb.pair_nonneg (sub_nonneg.mpr hx.right) (by linarith) ht
  rw [show X 2 - X 1 + (X 1 - x) = X 2 - x by ring,
      show X 1 - X 0 - (X 1 - x) = -(X 0 - x) by ring, hk.even] at hv
  exact hv

/-- A single pointwise comparison with no assumption about the order of
the exceptional pair. The short-interval hypothesis is needed only if
the first gap is longer than the entire remaining interior block. -/
theorem pointwise (hs : Sites n T X) (hx : InStrip n T X x)
    (hk : RatioKernel T K) (hb : BlockSigns n b)
    (hc : X (n-2)-X 1 < X 1-X 0 →
      n = 4 ∧ ShortControl (X (n-2)-X 1) (X 1-X 0) b) :
    0 ≤ ∑ i ∈ range n, K (X i - x) * b i := by
  rcases le_or_gt (2*x) (X 0 + X (n-2)) with h | h
  · exact hs.ordinary hx hk.toCircular hb h
  obtain ⟨rfl, hbnd⟩ := hc (by linarith [hx.right])
  exact hs.short hx hk hb h hbnd

end HeatKernel.FirstFoot
