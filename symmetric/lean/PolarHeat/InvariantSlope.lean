/-
Transfer a local radial slope bound to an arbitrary observation.
-/
import PolarHeat.PairAlternative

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

namespace Bridge
variable {v : V} {F : X → X → ℝ}


/-- Reduce a bound at a point by iterating a strict contraction.
The neighborhood is allowed to shrink at each finite step. -/
lemma improve_slope {f : X → ℝ} {m C θ : ℝ} (hm : 0 < m) (hθ : 0 ≤ θ)
    (ht : θ < 1) (hC : ∀ᶠ y in 𝓝 x, |f y - f x| ≤ C * dist y x)
    (h : ∀ᶠ y in 𝓝 x,
      |f y - f x| ≤ m * dist y x ∨ ∃ z, f z = f y ∧ dist z x ≤ θ * dist y x) :
    ∀ᶠ y in 𝓝 x, |f y - f x| ≤ m * dist y x := by
  have aux (n : ℕ) : ∀ᶠ y in 𝓝 x,
      |f y - f x| ≤ max m (θ^n*C) * dist y x := by
    induction n with
    | zero =>
      filter_upwards [hC] with y hy
      simpa using hy.trans (mul_le_mul_of_nonneg_right (le_max_right m C) dist_nonneg)
    | succ n ih =>
      obtain ⟨ρ,hρ,hr⟩ := Metric.eventually_nhds_iff.mp ih
      filter_upwards [h,Metric.ball_mem_nhds x hρ] with y hy h'
      rw [mem_ball] at h'
      rcases hy with hy | ⟨z,hz,hz'⟩
      · exact hy.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
      have hr' : dist z x < ρ := by
        exact (hz'.trans (mul_le_of_le_one_left dist_nonneg ht.le)).trans_lt h'
      rw [← hz]
      refine (hr hr').trans ((mul_le_mul_of_nonneg_left hz'
        (hm.le.trans (le_max_left _ _))).trans ?_)
      rw [← mul_assoc,max_mul_of_nonneg _ _ hθ,pow_succ,show θ^n*θ*C = θ^n*C*θ by ring]
      exact mul_le_mul_of_nonneg_right
        (max_le_max (mul_le_of_le_one_right hm.le ht.le) le_rfl) dist_nonneg
  have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one hθ ht).mul_const C
  rw [zero_mul] at hh
  obtain ⟨n,hn⟩ := (hh.eventually_le_const hm).exists
  simpa only [max_eq_left hn] using aux n

theorem EquivariantPair.slope (h : EquivariantPair F) (D : RadialMetric R T)
    (hf : Free R v) (hv : D.Stable v)
    {B C m : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hm : B < m)
    (hl : ∀ y z, |F T.pole y - F T.pole z| ≤ C * dist y z)
    (hflat : ∀ᶠ u in 𝓝 v,
      |F T.pole (T.chart u) - F T.pole (T.chart v)| ≤ B * dist (T.chart u) (T.chart v)) :
    ∀ᶠ y in 𝓝 (T.chart v), |F T.pole y - F T.pole (T.chart v)| ≤ m * dist y (T.chart v) := by
  let ε := (m-B)/(C+B+1)
  have he : 0 < ε := div_pos (sub_pos.mpr hm) (by positivity)
  have he' : (C+B+1)*ε = m-B := mul_div_cancel₀ _ (by positivity)
  obtain ⟨θ,hθ,ht,ha⟩ := h.alternative D hf hv he _ hflat
  refine improve_slope (hB.trans_lt hm) hθ ht (Eventually.of_forall fun y => hl y _) ?_
  filter_upwards [ha] with y hy
  rcases hy with ⟨u,hu,hu'⟩ | h
  · left
    have hd : dist (T.chart u) (T.chart v) ≤ dist y (T.chart u) + dist y (T.chart v) :=
      dist_triangle_left _ _ _
    change |F T.pole (T.chart u) - F T.pole (T.chart v)| ≤ B * dist (T.chart u) (T.chart v) at hu
    refine (abs_sub_le _ (F T.pole (T.chart u)) _).trans ?_
    linarith [hl y (T.chart u),mul_le_mul_of_nonneg_left hd hB,
      mul_le_mul_of_nonneg_left hu' (add_nonneg hC hB),congrArg (· * dist y (T.chart v)) he',
      mul_nonneg he.le (dist_nonneg (x := y) (y := T.chart v))]
  · exact Or.inr h

end Bridge
end
end PolarHeat
