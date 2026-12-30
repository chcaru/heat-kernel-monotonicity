/-
Assemble the topological cover, deck transformations, lifted flat and reflection.
-/
import PolarHeat.PanelReflection

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

/-- A compact sheet construction before choosing the intrinsic distance upstairs.
It records how a flat and the symmetry of its origin lift. -/
structure FlatLift {V X Y : Type} [NormedAddCommGroup V]
    [TopologicalSpace X] [TopologicalSpace Y] (p : Y → X) (f : V → X)
    (s : X → X) (Q : Submodule ℤ V) where
  covering : IsCoveringMap p
  axis : V → Y
  continuous : Continuous axis
  projects : ∀ v, p (axis v) = f v
  same : ∀ v w, axis v = axis w ↔ v-w ∈ Q
  through : ∀ y, p y = f 0 → ∃ v, axis v = y
  deck : ∀ y z, p y = p z → ∃ e : Y ≃ₜ Y, e y = z ∧ ∀ a, p (e a) = p a
  flip : Y → Y
  cont_flip : Continuous flip
  twice : Function.Involutive flip
  fix : flip (axis 0) = axis 0
  action : ∀ y, p (flip y) = s (p y)

namespace SymmetricPair

variable {T H X : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {M : SymmetricPair T H} [MetricSpace X]

namespace Orbit

variable (q : M.Orbit X) {U V : H →L[ℝ] H} {F : Submodule ℝ T} (h : M.Flat F)

open Set PolarQuotient Metric
variable [FiniteDimensional ℝ T] {r : ℝ} {a b c : M.Disk F r}

variable [CompactSpace X]

variable [DiscreteTopology (M.periods h)] [IsZLattice ℝ (M.periods h)]

variable {h}
namespace Panel
variable {Q : Submodule ℤ F} (d : Panel h Q)

variable {u v w : M.Disk F d.r}

def flatLift : FlatLift (d.model q).map (fun v : F => q.exp v) (q.move M.S) Q where
  covering := d.covering q
  axis := d.axis q
  continuous := (d.up_cont q).comp (continuous_const.prodMk continuous_id)
  projects := d.axis_projects q
  same := d.up_eq q _
  through y he := by
    obtain ⟨z,_,hz⟩ := d.through q (y := y) (by simpa only [Submodule.coe_zero,q.zero] using he)
    exact ⟨z,hz⟩
  deck y z he := by
    obtain ⟨v,hv,e⟩ := d.fiber q he
    exact ⟨d.deck q hv,e,d.translate_map q hv⟩
  flip := d.reflect q
  cont_flip := d.reflect_cont q
  twice := d.reflect_twice q
  fix := by rw [d.reflect_axis,neg_zero]
  action := d.reflect_projects q
end Panel
end Orbit
end SymmetricPair
end
end PolarHeat
