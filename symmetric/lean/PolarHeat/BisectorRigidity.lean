/-
At a simple bisector the mixed Hessian vanishes at every positive time if good times are unbounded.
-/
import PolarHeat.Midpoint
import PolarHeat.PaperQuantifiers

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {ι τ : Type} [Fintype ι] {R : ι → Factor V} {weight : ℝ → ℝ}
    {L Q H : Submodule ℤ V} {G : V → ℝ → V → ℝ} {W : τ → V}
    {c x v w z : V}

namespace Bisector
variable {K : ℝ → V → ℝ} {S : ℝ → ℝ}
    (h : ∀ y, Nearest L (mid z) y ↔ y = 0 ∨ y = z)
include h

variable [FiniteDimensional ℝ V] [DiscreteTopology L]

theorem hessian (hk : TwiceRegular L K) (hi : ¬ BddAbove (good L K))
    (hv : ⟪v,z⟫ = 0) (t : ℝ) (ht : 0 < t) :
    second (K t) (mid z) v z = 0 := by
  obtain ⟨_,D,hD⟩ := hk.mixed (mid z) v z
  rw [hD t ht]
  refine D.rigidity ?_ t ht
  rw [frequently_atTop]
  intro r
  obtain ⟨u,hu,hr⟩ := not_bddAbove_iff.mp hi r
  exact ⟨u,hr.le,(hD u hu.1).symm.trans
    (facet_hessian h hv (hk.smooth u hu.1) (hk.periodic u hu.1) hu.2)⟩

end Bisector
end
end PolarHeat
