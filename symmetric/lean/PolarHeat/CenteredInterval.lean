/-
Shrink a unit interval around an interior time. Keep the parameter change explicit at both endpoints.
-/
import PolarHeat.SpraySubinterval

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {g : E → Form E} {x : E} {z : E × E}

namespace IntervalChart

variable {U : E × E → C(I,E × E)} (H : GeodesicFamily g x U)

variable {f : ℝ → E × E} {a b : ℝ}

variable {h c t : ℝ}
def win (c h u : ℝ) := c-h+2*h*u

def pin (c h t : ℝ) := (t-c+h)/(2*h)

theorem left (hh : 0 < h) (t : ℝ) : win c h (pin c h t) = t := by
  unfold win pin
  field_simp
  ring

theorem right (hh : 0 < h) (t : ℝ) : pin c h (win c h t) = t := by
  unfold win pin
  field_simp
  ring

theorem inside (hh : 0 < h) (ht : t ∈ ball c h) : pin c h t ∈ Set.Ioo (0:ℝ) 1 := by
  rw [mem_ball,Real.dist_eq,abs_lt] at ht
  unfold pin
  constructor
  · apply div_pos _ (by positivity)
    linarith
  rw [div_lt_iff₀ (by positivity)]
  linarith

theorem span (hh : 0 < h) (ht : t ∈ I) : dist (win c h t) c ≤ h := by
  rw [Real.dist_eq,abs_le,win]
  exact ⟨by nlinarith [ht.1],by nlinarith [ht.2]⟩

lemma shrink {P : ℝ → ℝ → Prop} (hp : ∀ᶠ y : ℝ × ℝ in 𝓝 (0,c), P y.1 y.2) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t ∈ I, P h (win c h t) := by
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp hp
  filter_upwards [Ioo_mem_nhdsGT hδ] with h hh t ht
  apply hb (a := (h,win c h t))
  rw [mem_ball,Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_pos hh.1]
  exact max_lt hh.2 ((span hh.1 ht).trans_lt hh.2)

end IntervalChart
end
end PolarHeat.Geometry
