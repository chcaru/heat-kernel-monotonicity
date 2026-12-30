/-
Simultaneously choose the monic eigenfunctions and include each level in its invariant eigenspace.
-/
import PolarHeat.InvariantEigenspace
import PolarHeat.OrbitIndependence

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

structure Family (R : ι → Factor V) [Fintype (group R)] (L : Submodule ℤ V) (q : V) where
  coeffs : V → Functional V
  spec : ∀ x ∈ Weights R L q, Polynomial R L q x (coeffs x)

theorem make_family [FiniteDimensional ℝ V] [DiscreteTopology L] [IsZLattice ℝ L]
    (p : CentralForm R L) (f : Oriented R q) : Nonempty (Family R L q) := by
  classical
  have he (x : V) : ∃ A, x ∈ Weights R L q → Polynomial R L q x A := by
    by_cases hx : x ∈ Weights R L q
    · obtain ⟨A,hA⟩ := polynomial_exists p f hx.1 hx.2
      exact ⟨A,fun _ => hA⟩
    exact ⟨0,fun h => False.elim (hx h)⟩
  choose A h using he
  exact ⟨A,h⟩

namespace Family

variable (P : Family R L q)

def poly (x : V) := monic R x (P.coeffs x)

theorem independent (p : CentralForm R L) (f : Oriented R q) (t : ℝ) :
    LinearIndependent ℂ (fun i : Level R L q t => P.poly i.val) :=
  level_independent p f (A := fun i => P.coeffs i.val) (fun i => P.spec _ i.property.1)

variable [FiniteDimensional ℝ V]

theorem member (p : CentralForm R L) (hx : x ∈ Weights R L q) :
    P.poly x ∈ eigenspace R L (rate (energy R x)) :=
  (P.spec x hx).monic_eigen p

theorem level_span (p : CentralForm R L) (t : ℝ) :
    Submodule.span ℂ (Set.range fun i : Level R L q t => P.poly i.val) ≤ eigenspace R L t := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have hm := P.member p i.property.1
  rwa [i.property.2] at hm

end Family

end
end PolarHeat.Harmonic
