/-
Exact tensor formulas for the entire heat spectrum of an even-flip sphere product.
-/
import PolarHeat.ZonalLayer
import PolarHeat.SphereSupport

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

theorem all_layers (h : Weights r 0 s f R) (hs : 0 < s) (d : Law (even f) R D)
    (h₀ : ∀ x, D.layer 0 x = 1) : Formula r s f D := by
  obtain ⟨T,hp⟩ := projection h hs d h₀
  apply hp.formula hs
  intro e
  obtain ⟨A,hA,he⟩ := d.packet e
  rw [← he]
  exact packet_mem h hs d.form.toSimple hA.symmetric hA.periodic

end Spheres
end
end PolarHeat.ClassicalType
