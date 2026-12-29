/-
The first-band rise in all excluded simply connected classical cases and flat D of rank at least five.
-/
import PolarHeat.RankThreeRise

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


variable [FiniteDimensional ℝ V] {τ : Type} {D : Spectrum V τ}
    [DiscreteTopology (even f)] [IsZLattice ℝ (even f)]

theorem Family.rise (h : Family r s 0 m f R) (d : Law (even f) R D)
    (hn : 2 ≤ n) (hd : n = 3 → 0 < s) : NormalRise (even f) D.profile := by
  by_cases he : n = 2
  · subst n
    exact Band.rise h d
  have a : Weights r m s f R := ⟨h.toChart,h.short,h.middle.le,h.rows⟩
  exact a.vector_rise d hn (lt_of_not_ge fun hp => he (fewer h.middle.le h.short hn hd hp))

theorem Weights.high (h : Weights r m s f R) (d : Law (even f) R D)
    (hn : 4 ≤ n) : NormalRise (even f) D.profile := by
  have hd : n = 3 → 0 < s := fun h => by omega
  apply h.vector_rise d (by omega)
  exact lt_of_not_ge fun hp => by have := fewer h.middle h.short (by omega) hd hp;omega
end
end PolarHeat.ClassicalType
