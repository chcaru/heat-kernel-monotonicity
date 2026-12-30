/-
Exact heat support on equal sphere products divided by all even flips.
-/
import PolarHeat.SphereLevels
import PolarHeat.ActiveLevels

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Harmonic

open scoped ContDiff
namespace Spheres
variable {J : Fin (n+1) → ℕ}

variable [FiniteDimensional ℝ V] [DiscreteTopology (even f)] [IsZLattice ℝ (even f)]
    {τ : Type} {D : Spectrum V τ}

theorem active (h : Weights r 0 s f R) (d : Law (even f) R D) (t : ℝ) :
    D.layer t ≠ 0 ↔ ∃ J, Aligned J ∧ level (n := n) r s J = t := by
  haveI := group.finite d.form
  obtain ⟨q,hq⟩ := (Dynkin.arrangement d.form d.weyl).orient
  rw [d.active hq]
  constructor
  · rintro ⟨x,⟨hx,_⟩,rfl⟩
    obtain ⟨J,hJ,he⟩ := degrees hx
    exact ⟨J,hJ,(dispersion h he).symm⟩
  rintro ⟨J,hJ,rfl⟩
  obtain ⟨v,hv,hd⟩ := dominant_rep hq (frequency r f J)
  exact ⟨v,⟨orbit_integral d.form (hJ.integral h.toChart) hv,hd⟩,
    by rw [orbit_energy d.weyl hv,frequency_level h]⟩

end Spheres
end
end PolarHeat.ClassicalType
