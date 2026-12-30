/-
Evaluate a derivative taken in the uniform topology pointwise.
-/
import PolarHeat.FinitePacking

open Filter Metric
open scoped ContDiff Topology

namespace PolarHeat.Geometry
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace Vary

variable {G X : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace X]
    {s : Set E} {f : E → X → F} {x : E} {y : X} {m : ℕ}

variable [CompactSpace X]

theorem derivative_value (ho : IsOpen s) (h : ∀ x ∈ s, ∀ y, Regular G 1 f x y)
    (hx : x ∈ s) (v : E) (y : X) :
    (fderiv ℝ (pack f) x v) y = fderiv ℝ (fun p => f p y) x v := by
  rw [(derivative (m := 0) ho h hx).fderiv]
  change ((pack (vertical f) x) y) v = _
  rw [pack_eq (fun z => (h x hx z).step.1)]
  rfl
end Vary
end
end PolarHeat.Geometry
