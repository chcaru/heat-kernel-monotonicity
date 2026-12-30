/-
A single signed Weyl orbit of minimizing frequencies gives the leading real Weyl sum.
-/
import PolarHeat.ExceptionalMinimizers
import PolarHeat.ExceptionalFootValues
import PolarHeat.CyclicTerms

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Exceptional
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {a w : Fin n → V} {r m : ℝ} {x y z q d : V}
    {Q L : Submodule ℤ V} {i j k : Fin n} {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {e : Position n} {l : Row n} {B : List (Row n)}

variable {T : Table n} {u : Row n}

open Harmonic

omit [Fintype ι] in
theorem same_coefficient (A : Packet V) (h : A.Symmetric R) (hy : y ∈ orbit R x) :
    A.c y = A.c x := by
  obtain ⟨g,rfl⟩ := hy
  apply group.generate (P := fun U => A.c (U x) = A.c x) rfl _ g.property
  intro i U _ hu
  exact (A.reflect (h i) (U x)).trans hu

variable [Finite (group R)] [FiniteDimensional ℝ V] {τ : Type} {D : Spectrum V τ}
    [DiscreteTopology L] [IsZLattice ℝ L]

theorem leading (law : Law L R D) (p : Attained L R m) (hx : x ≠ 0)
    (h : ∀ v, integerOn L v → v ≠ 0 → energy R v ≤ m → v ∈ orbit R x ∨ -v ∈ orbit R x) :
    TypeA.Leading D m (realSum R x) := by
  obtain ⟨A,hA,he,ha,hf⟩ := law.first_packet p
  have hc (u) (hu : u ∈ orbitSet R x) := same_coefficient A hA.symmetric (in_orbit.mp hu)
  have h₀ : (0:V) ∉ orbitSet R x := fun hz => Diagram.nonzero hx (in_orbit.mp hz) rfl
  have hs : ∀ v ∈ A.S, v ≠ 0 → v ∈ orbitSet R x ∨ -v ∈ orbitSet R x := by
    simp_rw [in_orbit]
    exact fun v hv hn => h _ (A.integrality hA.periodic hv) hn (hf _ hv hn).le
  obtain ⟨b,hb,hh⟩ := A.signed_sum ha hs h₀
    (fun _ hu _ hv => (hc _ hu).trans (hc _ hv).symm) (negative_alternative _)
  refine ⟨p.positive,law.first p.lower,law.nonconstant p,A.c 0,b,hb,fun v => ?_⟩
  rw [← he,hh, realSum,Finset.sum_apply]

end
end PolarHeat.Exceptional
