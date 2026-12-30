/-
Group equal translates into finite nonnegative combinations of lower dominant orbit sums.
-/
import PolarHeat.ExponentialOrbits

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

open scoped NNReal
variable {A : Functional V}

/-- Strictly lower dominant integral weights, in the ordinary integral dominance order. -/
def LowerDominant (R : ι → Factor V) (L : Submodule ℤ V) (q u : V) : Set V :=
  {x | integerOn L x ∧ Dominant R q x ∧ u-x ∈ cone R q ∧ energy R x < energy R u}

lemma PositiveSum.lower_expansion (p : CentralForm R L) (f : Oriented R q)
    (h : PositiveSum R (lowerSet R L q v) A) :
    series A ∈ Submodule.span ℝ≥0 (orbitSum R '' LowerDominant R L q v) := by
  let D := Submodule.span ℝ≥0 (orbitSum R '' LowerDominant R L q v)
  induction h with
  | zero => rw [series_zero]; exact D.zero_mem
  | @basic u hu =>
    obtain ⟨x,hx,hd⟩ := dominant_rep f u
    have he : x ∈ LowerDominant R L q v :=
      ⟨orbit_integral p hu.1 hx,hd,(hu.2.1.moved hx).simple,
        (orbit_energy f.inv hx).trans_lt hu.2.2⟩
    have hh : orbitSum R x ∈ D := Submodule.subset_span ⟨x,he,rfl⟩
    rw [← orbit_series,average_orbit hx] at hh
    have hp := orbit_pos (R := R) x
    have ht : ((orbitSet R x).card:ℝ)⁻¹ •
        (((orbitSet R x).card:ℝ) • series (average R u)) ∈ D :=
      D.smul_mem (⟨_,(inv_pos.mpr hp).le⟩ : ℝ≥0) hh
    rwa [inv_smul_smul₀ hp.ne'] at ht
  | add _ _ i j => rw [series_add];exact D.add_mem i j
  | scale t ht _ i => rw [series_scale];exact D.smul_mem (⟨t,ht⟩ : ℝ≥0) i

end
end PolarHeat.Harmonic
