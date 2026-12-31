/-
Descend a periodic map preserving all quotient distances, keeping the projection formula.
-/
import PolarHeat.FlatCompact

namespace PolarHeat.Riemann
noncomputable section

variable {V : Type} [NormedAddCommGroup V] {X : Type} [MetricSpace X] {f : V → X}

theorem factor_image {L : Submodule ℤ V} [DiscreteTopology L]
    (h : ∀ a b, dist (f a) (f b) = dist (proj L a) (proj L b)) :
    ∃ g : Flat L → X, Isometry g ∧ (∀ v, g (proj L v) = f v) ∧ Set.range g = Set.range f := by
  have hp : Function.Surjective (proj L) := QuotientAddGroup.mk_surjective
  let g := f ∘ Function.surjInv hp
  have he : ∀ v, g (proj L v) = f v := by
    intro v
    apply dist_eq_zero.mp
    simp only [g,Function.comp_apply,h,Function.surjInv_eq,dist_self]
  refine ⟨g,?_,he,?_⟩
  · rw [isometry_iff_dist_eq]
    intro a b
    simp only [g,Function.comp_apply,h,Function.surjInv_eq]
  have hh : f = g ∘ proj L := funext fun v => (he v).symm
  rw [hh,Set.range_comp g (proj L),hp.range_eq,Set.image_univ]

end
end PolarHeat.Riemann
