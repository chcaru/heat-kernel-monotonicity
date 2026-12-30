/-
A fixed rise from the common edge whenever the quotient step is at least three.
-/
import PolarHeat.CyclicEdge
import PolarHeat.CyclicTransfer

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
theorem Family.edge_rise (h : Family r m e R) (law : Law L R D)
    (ht : 3 * index e L ≤ n) :
    NormalRise L D.profile := by
  let g := h.model law.form
  haveI := h.discrete g.hi
  haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by have := h.rank;omega)
  obtain ⟨i,j,hij⟩ := exists_pair_ne (Fin n)
  have hp := h.wider_foot g.lo g.hi ht hij
  have h₁ : 0 < (n:ℝ)-1 := by linarith [h.rank_real]
  have h₂ : 0 < (n:ℝ)-2 := by linarith [h.rank_real]
  have ha := (angle_sin h.rank).ne'
  have hh := h.size
  rcases h.terms law with ⟨hs,he⟩|⟨_,he⟩
  · rcases hs with hs|hs|hs
    · rw [hs] at he
      exact he.edge law h.rank hp (by positivity) (h.derivative_one i j)
    · have hn : n ≠ 7 := by
        have ht := h.index_dvd g.lo g.hi
        rw [hs] at ht
        omega
      have hb := angle_diff h.rank hn
      rw [hs] at he
      exact he.edge law h.rank hp (mul_ne_zero (by positivity) hb) (h.derivative_two i j)
    omega
  exact he.edge law h.rank hp (by positivity) (h.derivative_pair i j)

end
end PolarHeat.TypeA
