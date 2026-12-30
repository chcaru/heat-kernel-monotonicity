/-
The exact minimum on each lifted flat, with no coupling or regularity restriction.
-/
import PolarHeat.DeckCoordinates
import PolarHeat.LeafMinimum
import PolarHeat.ProjectedNearest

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

theorem nearest (x y : V) : ∃ z, Nearest (corootSpan Q) (x-y) z ∧
    dist (m.chart x) (m.chart y) = ‖x-y-z‖ := by
  have d := m.factors.split
  choose v hv hd using fun i : Index Q Λ => (m.leaf i).nearest
    (i.val.orthogonalProjectionOnto x) (i.val.orthogonalProjectionOnto y)
  have he := d.nearest (x:=x-y) (v:=v) (fun i => by rw [map_sub]; exact hv i)
  refine ⟨_,he,?_⟩
  apply (sq_eq_sq₀ dist_nonneg (norm_nonneg _)).mp
  rw [MetricProduct.square,d.norm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sub,map_sub,d.assemble]
  exact congrArg (·^2) (hd i)

theorem coset (x : V) {y : V} (hy : y ∈ Λ) :
    IsLeast ((fun v => ‖x-v‖) '' {u | u-y ∈ corootSpan Q})
      (dist (m.chart x) (m.move y (m.chart 0))) := by
  change IsLeast _ (dist (m.chart x) (m.center.move y _))
  rw [m.center.translates (included m.central hy)]
  obtain ⟨v,hv,he⟩ := m.nearest x y
  rw [he]
  refine ⟨⟨v+y,by simpa using hv.1,by rw [add_comm,sub_sub]⟩,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  simpa only [sub_sub_sub_cancel_right] using hv.2 (u-y) hu

end CompactModel
end
end PolarHeat.Riemann
