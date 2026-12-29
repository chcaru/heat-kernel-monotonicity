/-
Turn local estimates near each possible bridge point into an
estimate uniform in space. The observable may change sign.
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Bridge
noncomputable section

open MeasureTheory

variable {X : Type*} [MetricSpace X]

lemma uniform [CompactSpace X] {ι : Type*} {l : Filter ι} {P : ι → X → Prop}
    (h : ∀ x : X, ∀ᶠ p in l ×ˢ 𝓝 x, P p.1 p.2) : ∀ᶠ t in l, ∀ x, P t x := by
  have he : ∀ᶠ t in l, ∀ x ∈ (Set.univ : Set X), P t x := by
    refine isCompact_univ.induction_on (p := fun s => ∀ᶠ t in l, ∀ x ∈ s, P t x)
      (by simp) (fun _ _ e ht => ht.mono fun _ hh x hx => hh x (e hx)) ?_ ?_
    · intro s t hs ht
      filter_upwards [hs,ht] with t h1 h2 x hx
      exact hx.elim (h1 x) (h2 x)
    intro x _
    obtain ⟨p,hp,q,hq,hh⟩ := eventually_prod_iff.mp (h x)
    exact ⟨{y | q y}, mem_nhdsWithin_of_mem_nhds hq, hp.mono fun _ ht _ hy => hh ht hy⟩
  simpa using he

variable {ι : Type*} {l : Filter ι} {W J : ι → X → ℝ} {a : ℝ}

def LocalControl (l : Filter ι) (W J : ι → X → ℝ) (a : ℝ) (x : X) : Prop :=
  Tendsto (fun p : ι × X => J p.1 p.2 / W p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 a) ∨
  Tendsto (fun p : ι × X => W p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 0) ∧
    Tendsto (fun p : ι × X => J p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 0)

lemma uniform_error [CompactSpace X] (h : ∀ x, LocalControl l W J a x)
    (hp : ∀ᶠ t in l, ∀ x, 0 < W t x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in l, ∀ x, |J t x - a * W t x| ≤ ε * (W t x + 1) := by
  apply uniform
  intro x
  have hq : ∀ᶠ p in l ×ˢ 𝓝 x, 0 < W p.1 p.2 :=
    (tendsto_fst.eventually hp).mono fun p he => he p.2
  rcases h x with h1 | ⟨h1,h2⟩
  · filter_upwards [hq,h1.eventually (Metric.ball_mem_nhds _ hε)] with p hwp hbp
    rw [Real.dist_eq] at hbp
    rw [show J p.1 p.2 - a * W p.1 p.2 =
      (J p.1 p.2 / W p.1 p.2 - a) * W p.1 p.2 by rw [sub_mul,div_mul_cancel₀ _ hwp.ne'],
      abs_mul, abs_of_pos hwp]
    nlinarith
  have he := (h2.sub (h1.const_mul a)).abs
  rw [mul_zero, sub_zero, abs_zero] at he
  filter_upwards [hq,he.eventually (gt_mem_nhds hε)] with p hp' he'
  change |J p.1 p.2 - a * W p.1 p.2| < ε at he'
  nlinarith
end
end PolarHeat.Bridge
