/-
Every chord ending in the relative interior extends a little farther.
-/
import PolarHeat.Balance
import Mathlib.Analysis.Convex.Intrinsic

open Finset Real Filter MeasureTheory Module
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]
    {t s r : ℝ} {x y q v w z : V}

omit [FiniteDimensional ℝ V] in
theorem relative_extension {S : Set V}
    (hq : q ∈ intrinsicInterior ℝ S) (hz : z ∈ S) :
    ∃ t : ℝ, 0 < t ∧ t • (q-z) + q ∈ S := by
  obtain ⟨x,hx,rfl⟩ := hq
  let A := affineSpan ℝ S
  have hz' : z ∈ A := subset_affineSpan ℝ _ hz
  let f : ℝ → A := fun t => ⟨t • (x.val-z) + x.val,
    A.smul_vsub_vadd_mem t x.property hz' x.property⟩
  have hf : Continuous f := by unfold f; fun_prop
  have hf₀ : f 0 = x := Subtype.ext (by simp [f])
  have hu : ∀ᶠ t in 𝓝[>] (0:ℝ),f t ∈ ((↑) ⁻¹' S : Set A) :=
    (hf.continuousWithinAt).tendsto.eventually (mem_interior_iff_mem_nhds.mp (hf₀.symm ▸ hx))
  obtain ⟨t,ht,hm⟩ := (hu.and (self_mem_nhdsWithin (s := Set.Ioi (0:ℝ)))).exists
  exact ⟨t,hm,ht⟩
end
end PolarHeat
