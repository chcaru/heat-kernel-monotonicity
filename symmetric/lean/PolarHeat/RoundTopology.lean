/-
The projection determined by the quotient distance is continuous and open.
-/
import PolarHeat.RoundProjection

open Filter Real Module Submodule
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Round
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {x y : UnitVec E} {a b : Pair E} {r : ℝ}

variable {X : Type} [MetricSpace X] {p : Pair E → X}

omit [InnerProductSpace ℝ E] in
theorem anti_cont : Continuous (anti : Pair E → Pair E) := by
  unfold anti opposite
  fun_prop

theorem cost_cont (r : ℝ) (a : Pair E) : Continuous (fun b => cost r b a) := by
  unfold cost arc
  fun_prop

theorem cost_right (r : ℝ) (a : Pair E) : Continuous (cost r a) := by
  unfold cost arc
  fun_prop

namespace Projection
variable (h : Projection r p)
include h

theorem continuous : Continuous p := by
  rw [continuous_iff_continuousAt]
  intro a
  have hm : Continuous (fun b => dist (p b) (p a)) := by
    have he : (fun b => dist (p b) (p a)) =
        fun b => √(min (cost r b a) (cost r b (anti a))) := by
      ext
      rw [← h.formula,Real.sqrt_sq dist_nonneg]
    rw [he]
    exact ((cost_cont r a).min (cost_cont r _)).sqrt
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  simpa using hm.tendsto a

theorem open_map [FiniteDimensional ℝ E] : IsOpenMap p := by
  have hc : IsCompact {x : E | ‖x‖ = 1} := by
    simpa [Metric.sphere] using isCompact_sphere (0:E) 1
  haveI : CompactSpace (UnitVec E) := isCompact_iff_compactSpace.mp hc
  have hq := h.continuous.isClosedMap.isQuotientMap h.continuous h.onto
  intro U hU
  rw [← hq.isCoinducing.isOpen_preimage]
  have he : p ⁻¹' (p '' U) = U ∪ anti ⁻¹' U := by
    ext b
    constructor
    · rintro ⟨a,ha,hb⟩
      rcases (h.fiber b a).mp hb with rfl|rfl
      · exact .inl ha
      exact .inr ha
    rintro (hb|hb)
    · exact ⟨_,hb,rfl⟩
    exact ⟨_,hb,h.identify b⟩
  rw [he]
  exact hU.union (hU.preimage anti_cont)
end Projection
end
end PolarHeat.Round
