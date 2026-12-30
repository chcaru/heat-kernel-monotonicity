/-
A common local constant for the upper bound with cutoff and the lower bound up to a fixed radius.
-/
import PolarHeat.GaussianSandwich

open Filter Metric
open scoped ContDiff Topology

namespace PolarHeat.Riemann
noncomputable section
open Real

variable {d t R C u k m r A B : ℝ} {n : ℕ}

lemma compact_bound {X ι : Type} [TopologicalSpace X] [CompactSpace X] {l : Filter ι}
    {Q : ℝ → ι → X → Prop}
    (hm : ∀ r : ℝ, 0 < r → ∀ R, r ≤ R → ∀ t x, Q R t x → Q r t x)
    (hh : ∀ x, ∃ S ∈ 𝓝 x, ∃ r > 0, ∀ᶠ t in l, ∀ y ∈ S, Q r t y) :
    ∃ r > 0, ∀ᶠ t in l, ∀ y, Q r t y := by
  suffices h : ∃ r > 0, ∀ᶠ t in l, ∀ y ∈ (Set.univ : Set X), Q r t y by simpa using h
  apply isCompact_univ.induction_on (p := fun S : Set X =>
    ∃ r > 0, ∀ᶠ t in l, ∀ y ∈ S, Q r t y)
  · exact ⟨1,one_pos,by simp⟩
  · rintro S T hst ⟨r,hr,h⟩
    exact ⟨r,hr,h.mono fun _ ht y hy => ht y (hst hy)⟩
  · rintro S T ⟨a,ha,h₁⟩ ⟨b,hb,h₂⟩
    refine ⟨min a b,lt_min ha hb,?_⟩
    filter_upwards [h₁,h₂] with t ht hu x hx
    rcases hx with hx|hx
    · exact hm _ (lt_min ha hb) _ (min_le_left _ _) t x (ht x hx)
    exact hm _ (lt_min ha hb) _ (min_le_right _ _) t x (hu x hx)
  intro x _
  simpa using hh x

variable {X : Type} [MetricSpace X] {K : ℝ → X → X → ℝ} {x : X}

def Sharp (K : ℝ → X → X → ℝ) (d b t : ℝ) (x : X) : Prop :=
  0 < t ∧ ∀ y, b * |K t y x| ≤ comparisonWeight d t (min (dist y x ^ 2) b) ∧
    (dist y x ≤ b → b * comparisonWeight d t (dist y x ^ 2) ≤ K t y x)

theorem Sharp.shrink {a b : ℝ} (h : Sharp K d b t x) (hab : a ≤ b) : Sharp K d a t x := by
  refine ⟨h.1,fun y => ⟨?_,fun hy => ?_⟩⟩
  · exact (mul_le_mul_of_nonneg_right hab (abs_nonneg _)).trans
      ((h.2 y).1.trans (Comparison.mono d h.1 (min_le_min_left _ hab)))
  have hp := h.1
  exact (mul_le_mul_of_nonneg_right hab (by unfold comparisonWeight;positivity)).trans
    ((h.2 y).2 (hy.trans hab))
end
end PolarHeat.Riemann
