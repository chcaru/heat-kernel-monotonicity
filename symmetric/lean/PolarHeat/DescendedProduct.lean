/-
The product and compactness of all slices follow from the lattice
splitting and the original quotient metric.
-/
import PolarHeat.SliceQuotient
import PolarHeat.ProductVolume

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Deck
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L H Q : Submodule ℤ V} {i j k : ι} {x y z : V}

variable {X : Type} [MetricSpace X] {U : Type} [MetricSpace U]
    {Y : Piece R L → Type} [∀ i, MetricSpace (Y i)]
    {s t : Piece R L}

namespace Presentation
variable (p : Presentation X U R L Y) (d : Decomposition R L)


abbrev Component (s : Piece R L) := ↥(p.factor s)

def descent (d : Decomposition R L) : ProductCover X R L p.Component where
  up := Y
  joint := p.project ∘ p.P.e.symm
  onto := p.cover.onto.comp p.P.e.symm.surjective
  factor := p.image
  surj := p.onto
  cost := p.gap
  depends := by
    intro i a b z w hz hw hs
    rw [gap,p.same i hz hw hs]
    rfl
  distance := by
    intro a b
    simpa using p.joint (p.P.e.symm a) (p.P.e.symm b)
  localDistance := p.dist_quotient d

def product (d : Decomposition R L) : MetricProduct X p.Component :=
  Classical.choice ((p.descent d).product d)

include d in
lemma compact [CompactSpace X] (i : Piece R L) : CompactSpace (p.Component i) := by
  let P := p.product d
  have hc : Continuous (fun x => P.e x i) := (continuous_apply i).comp (Walk.project_continuous P)
  have hs : Function.Surjective (fun x => P.e x i) :=
    fun a => ⟨P.slice (p.project p.pole) i a,P.coordinate _ _ _⟩
  exact hs.compactSpace hc


include d in
theorem slice_cover (i : Piece R L) : Covering (p.image i) := by
  obtain ⟨r,hr,hu,-⟩ := p.cover.charts
  refine ⟨p.onto _,p.P.coordinate_joined p.pole p.cover.upstairs i,
    (p.product d).coordinate_joined (p.project p.pole) p.cover.downstairs i,r,hr,?_,?_⟩
  · intro a b hab
    rw [dist_slice,place,hu _ _ (by rwa [p.P.slice_dist]),p.P.slice_dist]
  intro a y hy
  obtain ⟨b,rfl⟩ := p.onto i y
  obtain ⟨w,hw,he⟩ := (p.dist_quotient d i a b).1
  rw [gap] at he
  refine ⟨p.act i w b,?_,((sq_eq_sq₀ dist_nonneg dist_nonneg).mp he).trans_lt hy⟩
  apply dist_eq_zero.mp
  have hh := (p.dist_quotient d i (p.act i w b) b).2 ⟨w,hw,rfl⟩
  rw [gap,dist_self] at hh
  exact (le_antisymm ((sq_le_sq₀ dist_nonneg le_rfl).mp hh) dist_nonneg)

end Presentation
end
end PolarHeat.Deck
