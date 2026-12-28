/-
Closed intervals concatenate without gaps, including their common endpoints.
-/
import ClassicalGroups.GridLine

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


open RatPoint

def Covers (l u : ℝ) := ∀ {n : ℕ} {t : ℝ} (b : Fin n),
  InBand n t → MoveBound n t → Translated (n+1) t →
  l ≤ n*t → n*t ≤ u → deriv (ShortTime.F b) t < 0

theorem Line.covers (L : Line) (h : L.ok = true) : Covers L.W.l.value L.W.u.value := by
  intro n t b hb hm hr hl hu
  exact L.applies h b hb hl hu hm hr

theorem Covers.join {l u v : ℝ} (h : Covers l u) (g : Covers u v) : Covers l v := by
  intro n t b hb hm hr hl hu
  rcases le_total (n*t) u with he|he
  · exact h b hb hm hr hl he
  exact g b hb hm hr he hu
end
end HeatKernel.FirstFoot.Ensemble
