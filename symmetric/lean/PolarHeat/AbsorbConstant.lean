/-
Allow a fixed constant in the estimate by spending half the exponential margin.
-/
import PolarHeat.ChartDecay

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

open Real

namespace Stencil
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Y : Type}
    {U P Q : Set E} {D : Y → E → ℝ} {K : ℝ → Y → E → F}
    {t δ M : ℝ}

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {V : Set G}
    {n : ℕ}

theorem fixed (hd : 0 < δ) (A : ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ c : ℝ, A * exp ((δ/2-c)/(4*t)) ≤ exp ((δ-c)/(4*t)) := by
  filter_upwards [absorb (half_pos hd) A 0] with t ht c
  simp only [pow_zero,div_one,step] at ht
  have he : exp ((δ/2-c)/(4*t)) = exp (-(δ/2)/(4*t)) * exp ((δ-c)/(4*t)) := by
    rw [← exp_add]
    congr 1
    ring
  rw [he,← mul_assoc]
  exact mul_le_of_le_one_left (exp_pos _).le ht

theorem jet_bound {u : E → F} (hu : ContDiffOn ℝ ∞ u U) (ho : IsOpen U)
    (n : ℕ) (hP : IsCompact P) (hs : P ⊆ U) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ i ≤ n, ∀ x ∈ P, ‖iteratedFDerivWithin ℝ i u U x‖ ≤ B := by
  have hh (i : ℕ) := hP.exists_bound_of_continuousOn
    ((hu.continuousOn_iteratedFDerivWithin (m := i) (WithTop.coe_le_coe.mpr le_top) ho.uniqueDiffOn).mono hs)
  induction n with
  | zero =>
    obtain ⟨a,ha⟩ := hh 0
    exact ⟨max 1 a,le_max_left ..,fun i hi x hx => by
      obtain rfl := Nat.eq_zero_of_le_zero hi
      exact (ha _ hx).trans (le_max_right ..)⟩
  | succ n ih =>
    obtain ⟨a,ha,he⟩ := ih
    obtain ⟨b,hb⟩ := hh (n+1)
    refine ⟨max a b,ha.trans (le_max_left ..),fun i hi x hx => ?_⟩
    rcases eq_or_lt_of_le hi with rfl|h
    · exact (hb _ hx).trans (le_max_right ..)
    exact (he i (Nat.le_of_lt_succ h) x hx).trans (le_max_left ..)
end Stencil
end
end PolarHeat.Geometry
