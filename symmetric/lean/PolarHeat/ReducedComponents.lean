/-
Only reduced curved components can support a nonzero projected shortest representative.
-/
import PolarHeat.UniversalDistance
import PolarHeat.HalfInterior
import PolarHeat.ManifoldDiagram
import PolarHeat.NonreducedCenter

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

include m in
theorem minimal {z : V} (hz : z ∈ Λ) (hm : InCell (corootSpan Q) z)
    (i : Index Q Λ) :
    let w := i.val.orthogonalProjectionOnto z
    let P := rootsIn Q i.val
    CentralValues P w ∧ mid w ∈ interior {x | InCell (corootSpan P) x} ∧
      (w ≠ 0 → ∀ b ∈ Dynkin.roots P, (2:ℝ) • b ∉ Dynkin.roots P) := by
  let w := i.val.orthogonalProjectionOnto z
  let P := rootsIn Q i.val
  have hi : w ∈ coweights P := project_weight _ (included m.central hz)
  have hc := Deck.project_cell i.val hm
  have hp := (m.leaf i).action.central
  have hg : CentralForm P (coweights P) :=
    ⟨hp.toSimple,hp.nonzero,included hp,fun j x hx => by rw [real_inner_comm];exact hx j⟩
  have hs : DiscreteTopology Λ := by
    obtain ⟨B,_,_,_,_,_,s,q,_⟩ := m.down
    obtain ⟨g,_⟩ := q.presentation s
    exact g.discrete
  haveI := hs
  haveI := discrete_subgroup (central_restrict m.central i.val).lower
  refine ⟨cell_labels hg.periods hi hc,half_interior hc,?_⟩
  intro hn b hb hd
  rcases (m.leaf i).shape with h|h
  · obtain ⟨j,_⟩ := hb
    exact h.1.false j
  obtain ⟨B,_,_,_,_,_,s,q,_⟩ := h.2.2.2.1
  have he : Realizes (m.leaf i).N P (corootSpan P) :=
    ⟨B,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,s,⟨q⟩⟩
  rw [Alcove.nonreduced (he.system h.1) hb hd] at hi
  have h₀ := hc.2 _ hi
  rw [sub_self,norm_zero,sub_zero] at h₀
  exact hn (norm_le_zero_iff.mp h₀)

end CompactModel
end
end PolarHeat.Riemann
