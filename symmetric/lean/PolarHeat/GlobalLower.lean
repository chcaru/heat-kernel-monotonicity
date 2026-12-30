/-
Extend the sharp lower Gaussian bound across the whole space by repeated bisection.
-/
import PolarHeat.ShortLower
import PolarHeat.MidpointGap
import PolarHeat.MassGrowth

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

variable {σ : ℝ → ℝ} {c : ℝ → X}

def Lower (K : ℝ → X → X → ℝ) (σ : ℝ → ℝ) : Prop :=
  ∃ A > (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ a x, A ≤ scale σ (energy a x) t * K t a x

lemma LowerRange.enlarge (h : LowerRange K σ r) (hr : 0 < r)
    (hk : Bridge.Semigroup μ K c) (hσ : ∀ t, 0 < t → 0 < σ t)
    (hs : ∀ t, 0 < t → σ (t/2) ≤ σ t) (hb : BallLower μ σ) (j : Joined X)
    (hgap : ∀ a x b : X, b ∈ midpoints a x → ∀ y, gap a x y ≤ 3 * dist y b ^ 2)
    :
    LowerRange K σ (3/2*r) := by
  classical
  obtain ⟨A,hA,ha⟩ := h.half hs hk.pos
  obtain ⟨U,hU,hu⟩ := hb
  let q := A^2 * exp (-3/2)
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
  have hp := hσ _ ht
  have hv : U*q ≤ μ.real (ball b (sqrt t)) * (q / σ t) := by
    rw [← mul_div_assoc,le_div_iff₀ hp,mul_right_comm]
    exact mul_le_mul_of_nonneg_right (h₂ b) hq.le
  have hw (y) (hy : y ∈ ball b (sqrt t)) : q / σ t ≤ mass K σ a x t y := by
    have hy' := (mem_ball.mp hy).trans h₃
    have hxy : dist a y ≤ r := by
      linarith [dist_triangle a b y,dist_comm y b,hm.1]
    have hyx : dist y x ≤ r := by linarith [dist_triangle y b x,hm.2]
    apply midpoint_lower (C := 3) ht hp hA (h₁ _ _ hxy) (h₁ _ _ hyx)
    have hh := pow_le_pow_left₀ dist_nonneg (mem_ball.mp hy).le 2
    rw [sq_sqrt ht.le] at hh
    exact (hgap _ _ _ hm y).trans (mul_le_mul_of_nonneg_left hh (by norm_num))
  have hl := disjoint_sum (s := {b}) (r := sqrt t) (b := U*q) (B := q / σ t)
    (hk.mass_integrable ht σ a x) (fun y => (hk.mass_pos ht hp _ _ y).le)
    (by simp) (by simpa using hv) (by simpa using hw)
  simpa only [card_singleton,Nat.cast_one,one_mul,hk.integral_mass ht] using hl

lemma weight_half (p : LaplaceData μ K) (S : Symmetries X) (j : Joined X)
    (t) (ht : 0 < t) (x : X) : diagWeight K x (t/2) ≤ diagWeight K x t :=
  inv_anti₀ (p.kernel.pos _ ht _ _) (diag_half p S j ht _)

/-- A uniform Gaussian lower bound with the sharp exponential constant,
also for pairs on the cut locus. -/
theorem lower_all (p : LaplaceData μ K) (D : RadialMetric R T)
    (g : DiagonalValue T K) (hk : Bridge.Semigroup μ K c) :
    Lower K (diagWeight K T.pole) := by
  obtain ⟨ρ,hρ,h⟩ := near_lower p T.S M.joining T.pole
  have aux (n : ℕ) : LowerRange K (diagWeight K T.pole) ((3/2)^n*ρ) := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact ih.enlarge (by positivity) hk
        (fun t ht => (weight_size p T.S M.joining ht _).1)
        (fun t ht => weight_half p T.S M.joining t ht _) (ball_lower p g)
        M.joining (fun _ _ _ => midpoint_upper p D)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (diam (Set.univ : Set X)/ρ)
    (show (1:ℝ) < 3/2 by norm_num)
  obtain ⟨A,hA,ha⟩ := aux n
  exact ⟨A,hA,ha.mono fun _ ht x y => ht _ _
    ((dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ x)
      (Set.mem_univ y)).trans ((div_lt_iff₀ hρ).mp hn).le)⟩

end Bridge
end
end PolarHeat
