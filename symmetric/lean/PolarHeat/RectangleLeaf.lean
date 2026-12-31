/-
The horizontal and vertical directions of every metric rectangle carry the smooth symmetric leaf construction.
-/
import PolarHeat.RectangleExponential
import PolarHeat.LeafSymmetric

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

variable [CompactSpace X] (S : Symmetries X)
include S

theorem radial : SymmetricPair.Radial q (p.directions d) := by
  intro v hv w hw
  rw [p.square,p.coordinates d S hv hw,p.square q.o (q.exp v),p.square q.o (q.exp w),
    p.horizontal_exp d hv,p.vertical_exp d hw,dist_self,dist_self]
  simp

def leaf : q.Leaf (p.directions d) :=
  ⟨p.summand d,p.radial d S,d⟩
end Rectangle
end
end PolarHeat
