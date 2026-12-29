/-
A scalar two-observable comparison on the shrinking time interval.
-/
import PolarHeat.FootRise

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Face
noncomputable section




/-- I is the mass, J the derivative tested against a corrected Gaussian. -/
structure Flow (I J : ℝ → ℝ) (u C : ℝ) : Prop where
  pos : 0 < I 0
  ci : ContinuousOn I (Set.Icc 0 u)
  cj : ContinuousOn J (Set.Icc 0 u)
  rates : ∀ v ∈ Set.Ioo 0 u, ∃ a b, HasDerivAt I a v ∧ HasDerivAt J b v ∧
    |a| ≤ C * (I v + I 0) ∧ |b| ≤ C * (I v + I 0)

variable {I J : ℝ → ℝ} {u v C : ℝ}

lemma variation {f : ℝ → ℝ} (hc : ContinuousOn f (Set.Icc 0 u)) (hu : 0 ≤ u)
    (hr : ∀ v ∈ Set.Ioo 0 u, ∃ a, HasDerivAt f a v ∧ |a| ≤ C) :
    |f u - f 0| ≤ C * u := by
  rcases hu.eq_or_lt with he|he
  · simp [← he]
  have hd (v) (hv : v ∈ Set.Ioo 0 u) : HasDerivAt f (deriv f v) v :=
    (hr v hv).choose_spec.1.differentiableAt.hasDerivAt
  obtain ⟨v,hv,hf⟩ := exists_hasDerivAt_eq_slope f _ he hc hd
  obtain ⟨a,ha,hb⟩ := hr v hv
  rw [← ha.deriv,hf,sub_zero,abs_div,abs_of_pos he] at hb
  exact (div_le_iff₀ he).mp hb

lemma Flow.bound (h : Flow I J u C) (hu : 0 ≤ u) (hc : 0 ≤ C) (hs : C*u ≤ 1/6) :
    ∀ v ∈ Set.Icc 0 u, I v ≤ 2*I 0 := by
  obtain ⟨w,hw,hm⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hu) h.ci
  have ha : |I w-I 0| ≤ C*(I w+I 0)*w := by
    apply variation (h.ci.mono (Set.Icc_subset_Icc_right hw.2)) hw.1
    intro z hz
    obtain ⟨a,_,hd,_,ha,_⟩ := h.rates z ⟨hz.1,hz.2.trans_le hw.2⟩
    exact ⟨a,hd,ha.trans (mul_le_mul_of_nonneg_left
      (add_le_add_left (hm (show z ∈ Set.Icc 0 u from ⟨hz.1.le,hz.2.le.trans hw.2⟩)) _) hc)⟩
  have hb : I 0 ≤ I w := hm (Set.left_mem_Icc.mpr hu)
  have ht := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hw.2 hc).trans hs)
    (show 0 ≤ I w + I 0 by linarith [h.pos])
  intro v hv
  exact (hm hv).trans (by linarith [(abs_le.mp ha).2,h.pos])


lemma Flow.deltas (h : Flow I J u C) (hu : 0 ≤ u) (hc : 0 ≤ C) (hs : C*u ≤ 1/6) :
    |I u-I 0| ≤ 3*C*u*I 0 ∧ |J u-J 0| ≤ 3*C*u*I 0 ∧ I 0 ≤ 2*I u := by
  have hb (v) (hv : v ∈ Set.Ioo 0 u) : C*(I v+I 0) ≤ 3*C*I 0 := by
    linarith only [mul_le_mul_of_nonneg_left (h.bound hu hc hs v ⟨hv.1.le,hv.2.le⟩) hc]
  have hi : |I u-I 0| ≤ 3*C*I 0*u := by
    apply variation h.ci hu
    intro z hz
    obtain ⟨a,_,ha,_,ha',_⟩ := h.rates z hz
    exact ⟨_,ha,ha'.trans (hb z hz)⟩
  have hj : |J u-J 0| ≤ 3*C*I 0*u := by
    apply variation h.cj hu
    intro z hz
    obtain ⟨_,b,_,he,_,he'⟩ := h.rates z hz
    exact ⟨_,he,he'.trans (hb z hz)⟩
  rw [mul_right_comm (3*C)] at hi hj
  exact ⟨hi,hj,by linarith [(abs_le.mp hi).1,mul_le_mul_of_nonneg_right hs h.pos.le]⟩

lemma Flow.ratio (h : Flow I J u C) (hu : 0 ≤ u) (hc : 0 ≤ C) (hs : C*u ≤ 1/6)
    {a : ℝ} (he : J 0 = a * I 0) :
    0 < I u ∧ |J u - a * I u| ≤ 6*C*(1+|a|)*u*I u := by
  obtain ⟨h₁,h₂,h₃⟩ := h.deltas hu hc hs
  refine ⟨by linarith [h.pos],?_⟩
  rw [show J u - a*I u = J u - J 0 - a*(I u-I 0) by rw [he];ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have h₄ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 3*C*(1+|a|)*u by positivity)
  linarith only [h₂,h₄,mul_le_mul_of_nonneg_left h₁ (abs_nonneg a)]
end
end PolarHeat.Face
