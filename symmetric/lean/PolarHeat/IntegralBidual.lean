/-
The reciprocal basis and the orthogonal complement separate integral cosets.
-/
import PolarHeat.DualBound

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

open Module
variable [FiniteDimensional ℝ V]

/-- Separation by the integral dual, for a lattice spanning its ambient space. -/
lemma bidual_full (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (h : ∀ z, integerOn L z → ∃ k : ℤ, ⟪z,x⟫ = k) : x ∈ L := by
  obtain ⟨d,b,rfl⟩ := basis_of_periods L
  rw [periods,Basis.mem_span_iff_repr_mem]
  intro i
  have hi : integerOn (periods b) (reciprocal b i) := by
    intro v hv
    obtain ⟨k,hk⟩ := (Basis.mem_span_iff_repr_mem ℤ b v).mp hv i
    exact ⟨k,(dual_inner b i v).trans hk.symm⟩
  obtain ⟨k,hk⟩ := h _ hi
  exact ⟨k,(hk.symm.trans (dual_inner b i x))⟩

lemma bidual_span (L : Submodule ℤ V)
    (h : ∀ z, integerOn L z → ∃ k : ℤ, ⟪z,x⟫ = k) :
    x ∈ Submodule.span ℝ (L : Set V) := by
  let S := Submodule.span ℝ (L : Set V)
  change x ∈ S
  rw [← S.orthogonal_orthogonal,Submodule.mem_orthogonal]
  intro z hz
  by_contra hn
  let r := (1/2:ℝ) / ⟪z,x⟫
  have ht : integerOn L (r • z) := by
    intro v hv
    refine ⟨0,?_⟩
    rw [real_inner_smul_left,real_inner_comm v z, S.mem_orthogonal z |>.mp hz v
      (Submodule.subset_span hv),mul_zero,Int.cast_zero]
  obtain ⟨k,hk⟩ := h _ ht
  rw [real_inner_smul_left,show r = (1/2:ℝ) / ⟪z,x⟫ from rfl,div_mul_cancel₀ _ hn] at hk
  have hh : (0:ℝ) < k ∧ (k:ℝ) < 1 := by rw [← hk];norm_num
  have : 0 < k ∧ k < 1 := by exact_mod_cast hh
  omega

end
end PolarHeat.Harmonic
