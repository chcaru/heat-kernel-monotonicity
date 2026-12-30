/-
A single differentiated face theorem suffices for every negative case at coroot periods.
-/
import PolarHeat.SignedFaceTest
import PolarHeat.CyclicStratum
import PolarHeat.ExceptionalStratum

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open ClassicalType
open scoped ContDiff

open Stratum Riemann
variable [FiniteDimensional ℝ V] {G : ℝ → V → ℝ}

theorem Cartan.finite_of_formula [DiscreteTopology (corootSpan R)]
    (c : Cartan R) (h : StarFlow R G) (hk : RegularKernel (corootSpan R) G)
    (hn : ¬c.Listed (corootSpan R)) (p : ∀ q d, Line R q d → Formula R G q d) :
    (good (corootSpan R) G).Finite := by
  cases c with
  | line | triangular | four => exact (hn trivial).elim
  | a a => exact a.finite_of_formula h hk p
  | signed a => exact a.finite_of_formula h hk hn p
  | exceptional t a u => exact t.certified.finite_of_formula a u h hk p
end
end PolarHeat
