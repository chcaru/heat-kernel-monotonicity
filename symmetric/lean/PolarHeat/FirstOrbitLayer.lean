/-
The first nonconstant term is a positive multiple of the real orbit sum plus a spatial constant.
-/
import PolarHeat.SingleOrbitTerm
import PolarHeat.SpectralMinimum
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

/-- Minimal among the nonzero dominant integral weights. -/
def MinimumWeight (R : ι → Factor V) (L : Submodule ℤ V) (q u : V) : Prop :=
  u ∈ Weights R L q ∧ u ≠ 0 ∧ ∀ v ∈ Weights R L q, v ≠ 0 → energy R u ≤ energy R v

variable [FiniteDimensional ℝ V] [DiscreteTopology L] [IsZLattice ℝ L]

lemma MinimumWeight.attained (h : MinimumWeight R L q u)
    (p : CentralForm R L) (f : Oriented R q) : Attained L R (energy R u) := by
  haveI := group.finite p
  refine ⟨fun v hv hn => ?_,u,h.1.1,h.2.1,rfl⟩
  obtain ⟨w,hw,hd⟩ := dominant_rep f v
  rw [← orbit_energy f.inv hw]
  refine h.2.2 _ ⟨orbit_integral p hv hw,hd⟩ ?_
  obtain ⟨g,rfl⟩ := hw
  exact (map_ne_zero_iff _ g.val.injective).mpr hn

variable {τ : Type} {D : Spectrum V τ}

theorem Law.first_orbit (d : Law L R D) (f : Oriented R q)
    (h : MinimumWeight R L q u)
    (ho : ∀ v ∈ Level R L q (rate (energy R u)), v = u ∨ v ∈ orbit R (-u)) :
    letI := group.finite d.form
    D.First (rate (energy R u)) ∧
    (¬ ∀ x, D.layer (rate (energy R u)) x = D.layer (rate (energy R u)) 0) ∧
    ∃ c b : ℝ, 0 < c ∧ ∀ x, D.layer (rate (energy R u)) x = c * (orbitSum R u x).re + b := by
  letI := group.finite d.form
  letI : Fintype (group R) := Fintype.ofFinite _
  have a := h.attained d.form f
  obtain ⟨A,hA,he,hn,hv⟩ := d.first_packet a
  refine ⟨d.first a.lower,d.nonconstant a,?_⟩
  rw [← he]
  refine A.first_sum hA.symmetric hn fun v hx hz => ?_
  obtain ⟨w,hw,hd⟩ := dominant_rep f v
  have hi := orbit_integral d.form (A.integrality hA.periodic hx) hw
  have hm := (orbit_energy d.weyl hw).trans (hv _ hx hz)
  rcases ho w ⟨⟨hi,hd⟩,congrArg rate hm⟩ with rfl|hh
  · exact Or.inl (orbit_rev hw)
  exact Or.inr (orbit_trans hh (orbit_rev hw))

end
end PolarHeat.Harmonic
