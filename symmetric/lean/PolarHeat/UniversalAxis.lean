/-
The universal flat chart is nonexpanding and identifies two points precisely modulo coroots.
-/
import PolarHeat.UniversalDistance

open Filter
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open PDE Harmonic Harmonic.Alcove
variable {X : Type} [MetricSpace X] {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {ι : Type} {Q : ι → Factor V} {Λ : Submodule ℤ V}

open Manifold Bundle Deck
open scoped Manifold
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable [Fintype ι] [FiniteDimensional ℝ V]

variable {a : V → X} {S : X → X ≃ᵢ X}

namespace CompactModel
variable (m : CompactModel X Q Λ)
attribute [local instance] CompactModel.metric MarkedProduct.metric
attribute [local instance] UniversalLeaf.metric

theorem chart_bound : LipschitzWith 1 m.chart := by
  apply LipschitzWith.mk_one
  intro x y
  obtain ⟨v,hv,he⟩ := m.nearest x y
  rw [he,dist_eq_norm]
  simpa only [sub_zero] using hv.2 0 (Submodule.zero_mem _)

theorem chart_fibers (x y : V) : m.chart x = m.chart y ↔ x-y ∈ corootSpan Q := by
  obtain ⟨v,hv,he⟩ := m.nearest x y
  rw [← dist_eq_zero,he,norm_eq_zero,sub_eq_zero]
  refine ⟨fun h => h.symm ▸ hv.1,fun h => ?_⟩
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  simpa only [sub_self,norm_zero] using hv.2 (x-y) h

end CompactModel
end
end PolarHeat.Riemann
