/-
Metric data on local flats. No hypothesis equates the global
distance to a lattice minimum, or identifies minimizing geodesics
with straight rays. The local overlap condition is Euclidean.
-/
import PolarHeat.Quotient
import Mathlib.Tactic.Module

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {X : Type*} [MetricSpace X] {L : Submodule ℤ V} {f : V → X} {a : X}

/-- At distances less than r the interior point and the continuation
of a segment are unique. These are metric injectivity-radius tests. -/
structure ShortUnique (X : Type*) [MetricSpace X] (r : ℝ) : Prop where
  between : ∀ a b p q : X, dist a b < r →
    dist a p + dist p b = dist a b → dist a q + dist q b = dist a b →
    dist a p = dist a q → p = q
  opposite : ∀ a b p q : X, ∀ d : ℝ, 2*d < r →
    dist a b = d → dist b p = d → dist a p = 2*d →
    dist b q = d → dist a q = 2*d → p = q

/-- A chart stands for a maximal flat through its pole. For example,
an intersection rule by the period lattice and an orthogonal Weyl
group implies the norm statement in 'overlap'. -/
structure LocalFlats (X : Type*) [MetricSpace X] (L : Submodule ℤ V) where
  charts : X → Set (V → X)
  r : ℝ
  positive : 0 < r
  unique : ShortUnique X r
  joining : ∀ a y : X, ∃ g, Segment g ∧ g 0 = a ∧ g 1 = y
  center : ∀ a, ∀ f ∈ charts a, f 0 = a
  small : ∀ a, ∀ f ∈ charts a, ∀ x y, ‖x-y‖ < r → dist (f x) (f y) = ‖x-y‖
  around : ∀ a b, dist a b < r → ∃ f ∈ charts a, ∃ x, ‖x‖ < r ∧ f x = b
  period : ∀ a, ∀ f ∈ charts a, ∀ x, ∀ z ∈ L, f (x-z) = f x
  overlap : ∀ a, ∀ f ∈ charts a, ∀ g ∈ charts a, ∀ x y, f x = g y →
    ∃ z ∈ L, ‖x-z‖ = ‖y‖

lemma scale_step {r : ℝ} (hr : 0 < r) (d : ℝ) : ∃ h : ℝ, 0 < h ∧ 2*h ≤ 1 ∧ 2*h*d < r := by
  let h := min (1/2) (r/(4*(|d|+1)))
  have hp : 0 < h := lt_min (by norm_num) (by positivity)
  refine ⟨h,hp,by linarith [show h ≤ 1/2 from min_le_left ..],?_⟩
  have he : h ≤ r/(4*(|d|+1)) := min_le_right ..
  have h' := (le_div_iff₀ (by positivity)).mp he
  nlinarith [le_abs_self d]

lemma scaled_induction {P : ℝ → Prop} {h : ℝ} (hp : 0 < h)
    (h0 : ∀ t ∈ Set.Icc (0:ℝ) 1, t ≤ 2*h → P t)
    (hs : ∀ t ∈ Set.Icc (0:ℝ) 1, 2*h < t → P (t-2*h) → P (t-h) → P t) :
    ∀ t ∈ Set.Icc (0:ℝ) 1, P t := by
  have hi (n : ℕ) : ∀ t ∈ Set.Icc (0:ℝ) 1, t ≤ n*h → P t := by
    induction n with
    | zero =>
      intro t ht he
      rw [Nat.cast_zero, zero_mul] at he
      exact h0 _ ht (by linarith)
    | succ n ih =>
      intro t ht he
      rw [Nat.cast_succ] at he
      rcases le_or_gt t (2*h) with e|e
      · exact h0 _ ht e
      exact hs _ ht e (ih _ ⟨by linarith,by linarith [ht.2]⟩ (by linarith))
        (ih _ ⟨by linarith,by linarith [ht.2]⟩ (by linarith))
  obtain ⟨n,hn⟩ := exists_nat_gt (1/h)
  exact fun t ht => hi n t ht (ht.2.trans ((div_lt_iff₀ hp).mp hn).le)
end
end PolarHeat
