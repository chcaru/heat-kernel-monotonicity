/-
Translate arbitrary nearest triples to the origin and express their circumcenter in two directions.
-/
import PolarHeat.NearestInterior

open Finset Real Filter MeasureTheory Module
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]
    {t s r : ℝ} {x y q v w z : V}

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [IsZLattice ℝ L] [DiscreteTopology L] in
theorem Nearest.shift (hx : x ∈ L) : Nearest L (q-x) z ↔ Nearest L q (z+x) := by
  constructor
  · intro hz
    refine ⟨L.add_mem hz.1 hx,fun y hy => ?_⟩
    have h := hz.2 _ (L.sub_mem hy hx)
    rwa [show q-x-z = q-(z+x) by abel,sub_sub_sub_cancel_right] at h
  intro hz
  refine ⟨by simpa using L.sub_mem hz.1 hx,fun y hy => ?_⟩
  have h := hz.2 _ (L.add_mem hy hx)
  rwa [show q-x-z = q-(z+x) by abel,show q-x-y = q-(y+x) by abel]

omit [FiniteDimensional ℝ V] in
theorem in_plane (hh : q ∈ affineSpan ℝ ({x,y,z} : Set V)) :
    ∃ a b : ℝ,q-x = a • (y-x) + b • (z-x) := by
  have hm : x ∈ ({x,y,z} : Set V) := Set.mem_insert ..
  have h := vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan hh
    (subset_affineSpan ℝ _ hm)
  rw [vectorSpan_eq_span_vsub_set_right ℝ hm] at h
  simp only [vsub_eq_sub,Set.image_insert_eq,Set.image_singleton,sub_self,
    Submodule.span_insert_zero,Submodule.mem_span_pair] at h
  obtain ⟨a,b,he⟩ := h
  exact ⟨a,b,he.symm⟩
end
end PolarHeat
