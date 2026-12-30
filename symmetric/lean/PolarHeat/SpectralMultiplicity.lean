/-
All invariant C² eigenfunctions, with exact complex dimension of every level including missing levels.
-/
import PolarHeat.PolarCoordinatesMap

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

open Dynkin
variable {U T : V ≃ₗᵢ[ℝ] V} {m n : ℕ}

variable [Fintype (group R)] {g h : V → ℝ}

namespace Family

variable (P : Family R L q)

open MeasureTheory Module
variable [FiniteDimensional ℝ V] [DiscreteTopology L] [IsZLattice ℝ L]
    {d : ι → ℕ}

theorem complete (p : CentralForm R L) (f : Oriented R q) (hn : Natural R d) (t : ℝ) :
    FiniteDimensional ℂ (eigenspace R L t) ∧
    Submodule.span ℂ (Set.range fun i : Level R L q t => P.poly i.val) = eigenspace R L t ∧
    finrank ℂ (eigenspace R L t) = (Level R L q t).ncard := by
  classical
  letI := borel V
  haveI : BorelSpace V := ⟨rfl⟩
  obtain ⟨μ,_,K,b⟩ := exists_average L
  letI := (level_finite R L q t).fintype
  have hi := b.injective_tests P p f hn t
  haveI := FiniteDimensional.of_injective _ hi
  have hl := LinearMap.finrank_le_finrank_of_injective hi
  rw [finrank_pi] at hl
  have hd := finrank_span_eq_card (P.independent p f t)
  have he := Submodule.eq_of_le_of_finrank_le (P.level_span p t) (hl.trans_eq hd.symm)
  rw [he] at hd
  exact ⟨inferInstance,he,hd.trans (Set.fintypeCard_eq_ncard _)⟩

end Family

end
end PolarHeat.Harmonic
