/-
The image of the isometry group is compact by pointwise compactness and the operator norm bound.
-/
import PolarHeat.IsometryMatrices
import PolarHeat.RootInvariance

open Filter Manifold
open scoped RealInnerProductSpace Topology Manifold ContDiff

namespace PolarHeat.Representation.Full
noncomputable section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {X : Type} [MetricSpace X] {b : X → H}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
    (h : Full E b)

open Metric

variable [CompactSpace X] [FiniteDimensional ℝ H]

theorem compact : IsCompact h.group := by
  let G := {p : (H →L[ℝ] H) × (X → X) | (∀ x y, dist (p.2 x) (p.2 y) = dist x y) ∧
    ∀ x, p.1 (b x) = b (p.2 x)}
  have hc : IsClosed G := by
    simp only [G,Set.setOf_and,Set.setOf_forall]
    apply IsClosed.inter
    · apply isClosed_iInter
      intro x
      apply isClosed_iInter
      intro y
      exact isClosed_eq (by fun_prop) continuous_const
    apply isClosed_iInter
    intro x
    have hb := h.smooth.continuous
    exact isClosed_eq (by fun_prop) (by fun_prop)
  let C := closedBall (0 : H →L[ℝ] H) 1 ×ˢ (Set.univ : Set (X → X))
  have hc' : IsCompact C := (isCompact_closedBall _ _).prod isCompact_univ
  have he : Prod.fst '' (C ∩ G) = h.group := by
    ext A
    constructor
    · rintro ⟨⟨A,f⟩,⟨-,hd,hb⟩,rfl⟩
      have hf : Isometry f := isometry_iff_dist_eq.mpr hd
      let e : X ≃ᵢ X := ⟨Equiv.ofBijective f ⟨hf.injective,onto_isometry hf⟩,hf⟩
      refine ⟨e,h.ext (fun x => (h.apply e x).trans (hb x).symm)⟩
    rintro ⟨e,rfl⟩
    refine ⟨(h.rep e,e),⟨⟨?_,Set.mem_univ _⟩,e.dist_eq,h.apply e⟩,rfl⟩
    simpa only [mem_closedBall,dist_zero_right] using h.bound e
  rw [← he]
  exact (hc'.inter_right hc).image continuous_fst

theorem closed : IsClosed h.group := h.compact.isClosed

end
end PolarHeat.Representation.Full
