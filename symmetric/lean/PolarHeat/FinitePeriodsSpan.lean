/-
A finite period index rules out any Euclidean direction.
-/
import PolarHeat.FullCorootIndex

open scoped Topology

namespace PolarHeat.Riemann
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}

open Deck

omit [Fintype ι] [FiniteDimensional ℝ V] in
theorem full_of_finite_periods [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (h : Finite (Λ ⧸ (corootSpan Q).comap Λ.subtype)) : curved Q = ⊤ := by
  let K := (corootSpan Q).comap Λ.subtype
  letI := Fintype.ofFinite (Λ ⧸ K)
  let n := Fintype.card (Λ ⧸ K)
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  apply top_unique
  rw [← IsZLattice.span_top (L:=Λ) (K:=ℝ)]
  refine Submodule.span_le.mpr ?_
  intro v hv
  let a : Λ := ⟨v,hv⟩
  have ha : n • a ∈ K := by
    apply (Submodule.Quotient.mk_eq_zero K).mp
    change K.mkQ (n • a) = 0
    rw [map_nsmul]
    exact card_nsmul_eq_zero
  have he : n • v ∈ curved Q := coroots_curved Q ha
  rw [← Nat.cast_smul_eq_nsmul ℝ] at he
  exact ((curved Q).smul_mem_iff hn).mp he

end
end PolarHeat.Riemann
