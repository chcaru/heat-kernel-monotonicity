/-
All the exclusions by the three explicit frequency tests in section 4.
-/
import PolarHeat.HighDegreeRise
import PolarHeat.CyclicEdgeRise

open Finset Real Filter
open scoped Topology

namespace PolarHeat.TypeA
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {e : Fin n → V} {r m : ℝ} {x y z : V}
    {i j k : Fin n} {s : Finset (Fin n)} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {a b d k' : ℕ} {l : ℤ}

open Harmonic Spacing

variable [FiniteDimensional ℝ V] {τ : Type} {D : Spectrum V τ}
    [DiscreteTopology L] [IsZLattice ℝ L]

omit [DiscreteTopology L] [IsZLattice ℝ L] in
theorem Family.test_all (h : Family r m e R) (law : Law L R D)
    (hx : ¬ (n = 4 ∧ index e L = 2)) : NormalRise L D.profile := by
  have hit (x : V) (hc : InCell L x)
      (hh : ∀ᶠ t in atTop, 0 < fderiv ℝ (D.profile t) x x) : NormalRise L D.profile :=
    ⟨x,0,hc,by simpa using hh⟩
  by_cases hd : 4 ≤ index e L
  · exact hit _ (Blocks.rise h law hd).1 (Blocks.rise h law hd).2
  have g := h.model law.form
  have he := h.index_dvd g.lo g.hi
  have hn := h.rank
  by_cases hs : n = 6 ∧ index e L = 3
  · obtain ⟨rfl,hs⟩ := hs
    exact hit _ (Six.rise h law hs).1 (Six.rise h law hs).2
  apply h.edge_rise law
  by_cases ha : index e L = 3
  · rw [ha] at he;omega
  by_cases hb : index e L = 2
  · rw [hb] at he;omega
  omega

end
end PolarHeat.TypeA
