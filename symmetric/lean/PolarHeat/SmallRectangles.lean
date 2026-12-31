/-
For small orthogonal logs the product coordinates of their sum can be read off separately.
-/
import PolarHeat.HorizontalContinuation
import PolarHeat.RectangleCorner

open Filter Topology Set
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

variable {A B X : Type} [MetricSpace A] [MetricSpace B] [MetricSpace X]

namespace Rectangle
variable (p : Rectangle X A B) {x y z : X}

open SymmetricPair
variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {M : SymmetricPair T H} {q : M.Orbit X} (d : q.Normal)
    {v w : T} {t : ℝ} [FiniteDimensional ℝ T]

theorem vertical_exp (hw : w ∈ (p.directions d)ᗮ) :
    (p.e (q.exp w)).1 = (p.e q.o).1 := by
  rw [p.complement] at hw
  exact p.swap.horizontal_exp d hw

theorem small_sum [CompactSpace X] (hv : v ∈ p.directions d) (hw : w ∈ (p.directions d)ᗮ)
    (h₁ : ‖v‖ < d.r) (h₂ : ‖w‖ < d.r) (h₃ : ‖v+w‖ < d.r) :
    p.e (q.exp (v+w)) = ((p.e (q.exp v)).1,(p.e (q.exp w)).2) := by
  refine p.opposite (p.horizontal_exp d hv) (p.vertical_exp d hw) ?_ ?_ ?_
  · rw [q.translated (p.summand d _ hv _ hw),← q.shift_pole,(q.move _).dist_eq]
  · rw [add_comm,q.translated (p.summand d _ hv _ hw).symm,← q.shift_pole,(q.move _).dist_eq]
  rw [(d.near _ h₃).1,(d.near _ h₁).1,(d.near _ h₂).1,norm_add_sq_real,hw _ hv]
  ring
end Rectangle
end
end PolarHeat
