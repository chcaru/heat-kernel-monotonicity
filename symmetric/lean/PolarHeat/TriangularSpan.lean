/-
Back substitution puts every orbit sum in the span of the monic polynomials.
-/
import PolarHeat.SpectralFamily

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

def span := Submodule.span ℂ (P.poly '' Weights R L q)

theorem poly_mem (hv : v ∈ Weights R L q) : P.poly v ∈ P.span :=
  Submodule.subset_span (Set.mem_image_of_mem P.poly hv)

variable [FiniteDimensional ℝ V] [DiscreteTopology L] [IsZLattice ℝ L]

theorem orbit_mem (p : CentralForm R L) (f : Oriented R q) (hv : v ∈ Weights R L q) :
    orbitSum R v ∈ P.span := by
  suffices ∀ n, ∀ u ∈ Weights R L q, countBelow R L u = n → orbitSum R u ∈ P.span
    from this _ v hv rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rintro u hu rfl
    obtain ⟨s,hs,c,hc⟩ := (P.spec u hu).expansion p f
    have he := P.poly_mem hu
    rw [poly,hc] at he
    have hh : (∑ i : s, c i • orbitSum R i.val) ∈ P.span := by
      refine P.span.sum_mem fun i _ => ?_
      have hm := hs i.property
      exact P.span.smul_of_tower_mem (c i)
        (ih _ (count_lt hu.1 hm.2.2.2) _ ⟨hm.1,hm.2.1⟩ rfl)
    exact (P.span.add_mem_iff_left hh).mp he

theorem average_mem (p : CentralForm R L) (f : Oriented R q) (hv : integerOn L v) :
    series (average R v) ∈ P.span := by
  obtain ⟨u,hu,hd⟩ := dominant_rep f v
  have hh := P.orbit_mem p f (show u ∈ Weights R L q from ⟨orbit_integral p hv hu,hd⟩)
  rw [← orbit_series,average_orbit hu] at hh
  have he := P.span.smul_of_tower_mem ((orbitSet R u).card:ℝ)⁻¹ hh
  rwa [inv_smul_smul₀ (orbit_pos u).ne'] at he

end Family

end
end PolarHeat.Harmonic
