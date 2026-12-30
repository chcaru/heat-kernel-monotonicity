/-
Normal coordinates upstairs and the metric data to be used for descent.
-/
import PolarHeat.FactorLogarithms
import PolarHeat.ShortComposition
import PolarHeat.UniformCover

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H X : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {M : SymmetricPair T H} [MetricSpace X]

namespace Orbit

variable (q : M.Orbit X) {U V : H →L[ℝ] H} {x : X} {F : Submodule ℝ T} (h : M.Flat F)

variable {Y : Type} [MetricSpace Y] {p : X → Y} {v w : T} {y : Y}
open Set Metric Riemann

/-- A local metric quotient with deck maps represented by matrices and
with point reversals preserving fibers. The logarithm is supplied upstairs. -/
structure Descent (p : X → Y) where
  d : q.Normal
  cover : LocalCover p
  deck : ∀ x y, p x = p y → ∃ U ∈ M.G, q.move U x = y ∧ ∀ t, p (q.move U t) = p t
  distance : ∀ x y, IsLeast ((fun z => dist x z) '' {z | p z = p y}) (dist (p x) (p y))
  reversal : ∀ u : T, ∃ s : Y ≃ᵢ Y,
    s (p (q.move (M.travel u) q.o)) = p (q.move (M.travel u) q.o) ∧ Function.Involutive s ∧
    ∀ y, s (p (q.move (M.travel u) (q.exp y))) = p (q.move (M.travel u) (q.exp (-y)))

namespace Normal
variable {q} (d : q.Normal)

theorem short_param (x : X) (hx : dist x q.o < d.r) :
    ∃ v, ‖v‖ < d.r ∧ q.exp v = x := by
  obtain ⟨v,hv,he⟩ := q.shortest x
  exact ⟨v,by rwa [he,dist_comm],hv⟩

theorem smooth_at (x : X) (hx : dist x q.o < d.r) :
    ContDiffAt ℝ ∞ d.L (q.b x) := by
  obtain ⟨v,hv,rfl⟩ := d.short_param x hx
  rw [q.image]
  exact (d.near _ hv).2.2

def origin [CompactSpace X] : OpenPartialHomeomorph X T where
  toFun y := d.L (q.b y)
  invFun := q.exp
  source := ball q.o d.r
  target := ball 0 d.r
  map_source' := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := d.short_param x hx
    rwa [q.image,(d.near v hv).2.1,mem_ball,dist_zero_right]
  map_target' := by
    intro v hv
    rw [mem_ball,dist_zero_right] at hv
    rwa [mem_ball,dist_comm,(d.near v hv).1]
  left_inv' := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := d.short_param x hx
    rw [q.image,(d.near v hv).2.1]
  right_inv' := by
    intro v hv
    rw [mem_ball,dist_zero_right] at hv
    rw [q.image,(d.near v hv).2.1]
  continuousOn_toFun := fun y hy =>
    ((d.smooth_at y hy).continuousAt.comp q.continuous.continuousAt).continuousWithinAt
  continuousOn_invFun := q.exp_cont.continuousOn
  open_source := isOpen_ball
  open_target := isOpen_ball

end Normal
end Orbit
end SymmetricPair
end
end PolarHeat
