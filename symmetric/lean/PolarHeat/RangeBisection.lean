/-
Bisection of the sharp Gaussian lower bound with an arbitrary uniform hinge constant.
-/
import PolarHeat.GlobalLower

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace
open PDE MeasureTheory Metric Module Bridge

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V}
    {X : Type} [MetricSpace X] {L : Submodule ℤ V}
    {M : LocalFlats X L} {T : Transvection M}
    {a b x y : X} {r t s h : ℝ}

variable {K : ℝ → X → X → ℝ} [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] [CompactSpace X]

namespace Bridge

variable {wgt : ℝ → ℝ} {c : ℝ → X}

lemma LowerRange.with_constant {C : ℝ} (hc : 0 < C) (h : LowerRange K wgt r) (hr : 0 < r)
    (hk : Bridge.Semigroup μ K c) (hwgt : ∀ t, 0 < t → 0 < wgt t)
    (hs : ∀ t, 0 < t → wgt (t/2) ≤ wgt t) (hb : BallLower μ wgt) (j : Joined X)
    (hgap : ∀ a x b : X, b ∈ midpoints a x → ∀ y, gap a x y ≤ C * dist y b ^ 2)
    :
    LowerRange K wgt (3/2*r) := by
  classical
  obtain ⟨A,hA,ha⟩ := h.half hs hk.pos
  obtain ⟨U,hU,hu⟩ := hb
  let q := A^2 * exp (-C/2)
  have hq : 0 < q := by unfold q; positivity
  refine ⟨U*q,mul_pos hU hq,?_⟩
  have ht : Tendsto sqrt (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using! continuous_sqrt.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Set.Ioi 0))
  filter_upwards [self_mem_nhdsWithin,ha,hu,ht.eventually
    (gt_mem_nhds (show (0:ℝ) < r/4 by positivity))] with t ht h₁ h₂ h₃ a x hx
  change 0 < t at ht
  change sqrt t < r/4 at h₃
  obtain ⟨f,hf,hf₀,hf₁⟩ := j a x
  let b := f (1/2)
  have hm : b ∈ midpoints a x := by rw [← hf₀,← hf₁]; exact segment_mid hf
  have hp := hwgt _ ht
  have hv : U*q ≤ μ.real (ball b (sqrt t)) * (q / wgt t) := by
    rw [← mul_div_assoc,le_div_iff₀ hp,mul_right_comm]
    exact mul_le_mul_of_nonneg_right (h₂ b) hq.le
  have hw (y) (hy : y ∈ ball b (sqrt t)) : q / wgt t ≤ mass K wgt a x t y := by
    have hy' := (mem_ball.mp hy).trans h₃
    have hxy : dist a y ≤ r := by
      linarith [dist_triangle a b y,dist_comm y b,hm.1]
    have hyx : dist y x ≤ r := by linarith [dist_triangle y b x,hm.2]
    apply midpoint_lower (C := C) ht hp hA (h₁ _ _ hxy) (h₁ _ _ hyx)
    have hh := pow_le_pow_left₀ dist_nonneg (mem_ball.mp hy).le 2
    rw [sq_sqrt ht.le] at hh
    exact (hgap _ _ _ hm y).trans (mul_le_mul_of_nonneg_left hh hc.le)
  have hl := disjoint_sum (s := {b}) (r := sqrt t) (b := U*q) (B := q / wgt t)
    (hk.mass_integrable ht wgt a x) (fun y => (hk.mass_pos ht hp _ _ y).le)
    (by simp) (by simpa using hv) (by simpa using hw)
  simpa only [card_singleton,Nat.cast_one,one_mul,hk.integral_mass ht] using hl

end Bridge
end
end PolarHeat
