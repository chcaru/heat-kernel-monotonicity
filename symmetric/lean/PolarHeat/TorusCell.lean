/-
An injective set and its full inverse image restricted to the cell have the same measure.
-/
import PolarHeat.TorusLaw

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Torus
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Submodule ℤ E} [DiscreteTopology L]


open Module FlatLaw Harmonic
open scoped ENNReal Pointwise

variable [FiniteDimensional ℝ E] {n : ℕ} (b : Basis (Fin n) ℝ E)
    [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace (Flat (periods b))] [BorelSpace (Flat (periods b))]


omit [MeasurableSpace (Flat (periods b))] [BorelSpace (Flat (periods b))] in
lemma injective_cell {U : Set E} (ho : MeasurableSet U) (hi : Set.InjOn (proj (periods b)) U) :
    volume ((proj (periods b)) ⁻¹' (proj (periods b) '' U) ∩ ZSpan.fundamentalDomain b) =
      volume U := by
  let L := periods b
  have he : (proj L) ⁻¹' (proj L '' U) = ⋃ g : L, g +ᵥ U := by
    ext x
    constructor
    · rintro ⟨u,hu,he⟩
      refine Set.mem_iUnion.mpr ⟨⟨x-u,proj_eq.mp he⟩,Set.mem_vadd_set.mpr ⟨u,hu,?_⟩⟩
      exact sub_add_cancel x u
    · intro hx
      obtain ⟨g,hg⟩ := Set.mem_iUnion.mp hx
      obtain ⟨u,hu,rfl⟩ := Set.mem_vadd_set.mp hg
      exact ⟨u,hu,proj_eq.mpr (by change (g:E) + u - u ∈ L; rw [add_sub_cancel_right]; exact g.property)⟩
  have hd : Pairwise (Function.onFun Disjoint
      (fun g : L => (g +ᵥ U) ∩ ZSpan.fundamentalDomain b)) := by
    intro g k hne
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨u,hu,hg⟩ := Set.mem_vadd_set.mp hx.1
    obtain ⟨v,hv,hk⟩ := Set.mem_vadd_set.mp hy.1
    have h : (g:E) + u = (k:E) + v := hg.trans hk.symm
    have e : v - u = (g:E) - k := by rw [sub_eq_sub_iff_add_eq_add]; rw [add_comm, h, add_comm]
    have huv := hi hu hv (proj_eq.mpr (e.symm ▸ L.sub_mem g.property k.property))
    rw [huv] at h
    exact hne (Subtype.ext (add_right_cancel h))
  haveI : VAddInvariantMeasure L E volume :=
    ⟨fun z A _ => measure_preimage_add volume (z : E) A⟩
  have hf : IsAddFundamentalDomain L (ZSpan.fundamentalDomain b) (volume : Measure E) :=
    ZSpan.isAddFundamentalDomain b volume
  rw [he,Set.iUnion_inter,measure_iUnion hd
    (fun g => (ho.const_vadd g).inter (ZSpan.fundamentalDomain_measurableSet b))]
  exact (hf.measure_eq_tsum U).symm

end
end PolarHeat.Riemann.Torus
