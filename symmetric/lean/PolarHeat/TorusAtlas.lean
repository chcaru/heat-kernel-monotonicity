/-
Construct the quotient atlas for an arbitrary discrete period group. Two continuous lifts differ locally by translation.
-/
import PolarHeat.Quotient
import Mathlib.Topology.Covering.Quotient
import Mathlib.Geometry.Manifold.Riemannian.Basic

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Torus
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Submodule ℤ E} [DiscreteTopology L]


omit [InnerProductSpace ℝ E] in
theorem projection (L : Submodule ℤ E) [DiscreteTopology L] :
    IsCoveringMap (proj L) :=
  (L.toAddSubgroup.isAddQuotientCoveringMap
    (isDiscrete_iff_discreteTopology.mpr (inferInstanceAs (DiscreteTopology L)))).isCoveringMap

def Atlas (L : Submodule ℤ E) [DiscreteTopology L] [ChartedSpace E (Flat L)] : Prop :=
  ∀ e ∈ atlas E (Flat L), Set.EqOn e.symm (proj L) e.target

omit [InnerProductSpace ℝ E] in
lemma atlas_exists (L : Submodule ℤ E) [DiscreteTopology L] :
    ∃ _ : ChartedSpace E (Flat L), Atlas L := by
  have hi (z : Flat L) : ∃ e : OpenPartialHomeomorph (Flat L) E,
      z ∈ e.source ∧ Set.EqOn e.symm (proj L) e.target := by
    obtain ⟨y,rfl⟩ := (show Function.Surjective (proj L) from QuotientAddGroup.mk_surjective) z
    obtain ⟨e,he,h⟩ := (projection L).isLocalHomeomorph y
    refine ⟨e.symm,?_,?_⟩
    · rw [h]; exact e.map_source he
    intro x _
    exact congrFun h.symm x
  choose e he hh using hi
  let A : ChartedSpace E (Flat L) :=
    ⟨Set.range e,e,he,fun z => ⟨z,rfl⟩⟩
  refine ⟨A,?_⟩
  rintro _ ⟨z,rfl⟩
  exact hh z

omit [InnerProductSpace ℝ E] in
lemma translation {Y : Type} [TopologicalSpace Y] {x : Y} {f g : Y → E}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (h : ∀ᶠ y in 𝓝 x, proj L (f y) = proj L (g y)) :
    ∀ᶠ y in 𝓝 x, f y = g y + (f x - g x) := by
  obtain ⟨U,ho,hu,hi⟩ := (projection L).isLocalHomeomorph.isLocallyInjective (f x - g x)
  filter_upwards [h,(hf.sub hg).eventually (ho.mem_nhds hu)] with y hy h'
  have he : f y - g y = f x - g x := hi h' hu (by simp only [Pi.sub_apply,map_sub,hy,h.self_of_nhds,sub_self])
  rw [← he,add_sub_cancel]

end
end PolarHeat.Riemann.Torus
