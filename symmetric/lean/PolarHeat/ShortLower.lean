/-
Local lower estimates with a common weight for the heat kernel and small balls.
-/
import PolarHeat.LocalMass
import PolarHeat.DiagonalWeight
import PolarHeat.GaussianInput
import PolarHeat.BridgeTail
import PolarHeat.BridgeControls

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

def LowerRange (K : ℝ → X → X → ℝ) (σ : ℝ → ℝ) (r : ℝ) : Prop :=
  ∃ A > (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ a x, dist a x ≤ r →
    A ≤ scale σ (energy a x) t * K t a x

def BallLower (μ : Measure X) (σ : ℝ → ℝ) : Prop :=
  ∃ U > (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x : X,
    U * σ t ≤ μ.real (ball x (sqrt t))

omit [InnerProductSpace ℝ V] in
lemma ball_lower (p : LaplaceData μ K) (g : DiagonalValue T K) :
    BallLower μ (diagWeight K T.pole) := by
  obtain ⟨a,D,B,r,e⟩ := p.estimates
  obtain ⟨d,A,hA,hg⟩ := g
  have he (t) (ht : 0 < t) : K t a a = K t T.pole T.pole :=
    le_antisymm (diag_bound p T.S M.joining ht _ _ _) (diag_bound p T.S M.joining ht _ _ _)
  have hg' : Tendsto (fun t : ℝ => t^d * K t a a) (𝓝[>] 0) (𝓝 A) := by
    refine hg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [he _ ht]
  obtain ⟨U,hU,h⟩ := e.sqrt_lower p.kernel hA hg'
  refine ⟨U*(A/2),by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,h,hg.eventually (lt_mem_nhds (half_lt_self hA))]
    with t ht h₁ h₂ x
  refine le_trans ?_ (h₁ x)
  rw [diagWeight,mul_inv_le_iff₀ (p.kernel.pos _ ht T.pole T.pole),mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_of_lt h₂) hU.le

lemma near_lower (p : LaplaceData μ K) (S : Symmetries X) (j : Joined X) (o : X) :
    ∃ r > (0:ℝ), LowerRange K (diagWeight K o) r := by
  obtain ⟨a,D,B,r,e⟩ := p.estimates
  refine ⟨r,e.radius,exp (-B*r^2),exp_pos _,?_⟩
  filter_upwards [self_mem_nhdsWithin,e.correction] with t ht hc x y hxy
  have hB := e.bound
  have hu : -B*r^2 ≤ Walk.remainder K a t x y := by
    unfold Walk.remainder
    linarith [(abs_le.mp (hc x y hxy)).1,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hxy 2) hB.le]
  have hp := p.kernel.pos _ ht o o
  have he : K t a a = K t o o :=
    le_antisymm (diag_bound p S j ht _ _ _) (diag_bound p S j ht _ _ _)
  refine (exp_le_exp.mpr hu).trans (le_of_eq ?_)
  rw [scale,diagWeight,p.kernel.exact ht a x y,Walk.amp,he,Walk.bump,energy,
    show dist x y ^ 2 / 2 / (2*t) = dist x y ^ 2 / (4*t) by ring,neg_div,exp_neg]
  field_simp

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] in
lemma LowerRange.half (h : LowerRange K σ r)
    (hs : ∀ t : ℝ, 0 < t → σ (t/2) ≤ σ t) (hp : ∀ t, 0 < t → ∀ a b, 0 < K t a b) :
    ∃ A > (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ a x, dist a x ≤ r →
      A ≤ σ t * exp (dist a x ^ 2 / (2*t)) * K (t/2) a x := by
  obtain ⟨A,hA,h⟩ := h
  refine ⟨A,hA,?_⟩
  filter_upwards [self_mem_nhdsWithin,half_time.eventually h] with t ht h a x hx
  have h' := h a x hx
  rw [scale,energy,show dist a x ^ 2 / 2 / (2*(t/2)) = dist a x ^ 2 / (2*t) by ring] at h'
  exact h'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hs _ ht)
    (exp_pos _).le) (hp _ (half_pos ht) _ _).le)

end Bridge
end
end PolarHeat
