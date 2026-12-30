/-
Orthogonal splitting, simultaneous ADE decomposition, and invariance of all periods under each shortest reflection.
-/
import PolarHeat.ShortestReflection
import PolarHeat.TorusAcuteLaw

open Finset Real Filter MeasureTheory Module
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {L : Submodule ℤ V}
    {t s r : ℝ} {x y q v w z : V}

variable (m : Minimum L r) (h : TriangleLaw L)

open Harmonic
include m h

variable [FiniteDimensional ℝ V] [DiscreteTopology L]

theorem Minimum.sum_at : ADE.SumAt r (Submodule.span ℤ (Roots L r)) := by
  obtain ⟨S,q,b,_,hf,he⟩ := ADE.base_exists m h
  exact he ▸ b.sum_at hf

theorem Minimum.preserves (hx : x ∈ Roots L r) (hy : y ∈ L) :
    Harmonic.reflect x y ∈ L := by
  obtain ⟨u,hu,v,hv,rfl⟩ := (m.split h).decompose hy
  have hr : Harmonic.reflect x v = v := by
    have he := hv.2 x (Submodule.subset_span hx)
    rw [Harmonic.reflect,Mirror.linear_eq]
    simp only [he,mul_zero,zero_div,zero_smul,sub_zero]
  rw [map_add,hr]
  refine L.add_mem ?_ hv.1
  change u ∈ L.comap ((Harmonic.reflect x).toLinearEquiv.toLinearMap.restrictScalars ℤ)
  exact (show Submodule.span ℤ (Roots L r) ≤ L.comap ((Harmonic.reflect x).toLinearEquiv.toLinearMap.restrictScalars ℤ) from
    Submodule.span_le.mpr fun z hz => (m.reflected h hx hz).1) hu
end
end PolarHeat
