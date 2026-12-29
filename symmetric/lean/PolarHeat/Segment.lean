/-
Metric formulation of the question. A segment has constant speed
and realizes distance on every subinterval. We use a fixed parameter
interval and allow constant curves in the weak condition.
-/
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section



variable {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X}

def Segment (γ : ℝ → X) : Prop :=
  ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
    dist (γ a) (γ b) = |a - b| * dist (γ 0) (γ 1)

def Decreases (K : X → X → ℝ) : Prop :=
  ∀ γ : ℝ → X, Segment γ → AntitoneOn (fun u => K (γ 0) (γ u)) (Set.Icc (0 : ℝ) 1)

def StrictlyDecreases (K : X → X → ℝ) : Prop :=
  ∀ γ : ℝ → X, Segment γ → 0 < dist (γ 0) (γ 1) →
    StrictAntiOn (fun u => K (γ 0) (γ u)) (Set.Icc (0 : ℝ) 1)

lemma Segment.between (h : Segment γ) {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hle : s ≤ t) :
    dist (γ 0) (γ s) + dist (γ s) (γ t) = dist (γ 0) (γ t) := by
  have hz : 0 ∈ Set.Icc (0 : ℝ) 1 := by simp
  rw [h _ hz _ hs, h _ hs _ ht, h _ hz _ ht, zero_sub, zero_sub, abs_neg, abs_neg,
    abs_of_nonneg hs.1, abs_of_nonneg ht.1, abs_of_nonpos (sub_nonpos.mpr hle)]
  ring

lemma Segment.pos (h : Segment γ) (he : 0 < dist (γ 0) (γ 1))
    {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hle : s < t) : 0 < dist (γ s) (γ t) := by
  rw [h s hs t ht]
  exact mul_pos (abs_pos.mpr (sub_ne_zero.mpr hle.ne)) he

lemma strict_weak {Y : Type*} [MetricSpace Y] {K : Y → Y → ℝ}
    (h : StrictlyDecreases K) : Decreases K := by
  intro g hg
  by_cases e : 0 < dist (g 0) (g 1)
  · exact (h g hg e).antitoneOn
  intro a ha b hb _
  have he : g a = g b := dist_eq_zero.mp (by rw [hg a ha b hb, le_antisymm
    (not_lt.mp e) dist_nonneg, mul_zero])
  simp only [he, le_refl]
end
end PolarHeat
