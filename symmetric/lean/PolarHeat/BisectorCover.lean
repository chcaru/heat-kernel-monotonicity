/-
Apply the midpoint obstruction to the analytic data on the compact cover.
-/
import PolarHeat.BisectorNormal
import PolarHeat.MixedSeparation

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Bridge

variable {ι τ : Type} [Fintype ι] {R : ι → Factor V} {weight : ℝ → ℝ}
    {L Q H : Submodule ℤ V} {G : V → ℝ → V → ℝ} {W : τ → V}
    {c x v w z : V}

namespace Bisector
variable {K : ℝ → V → ℝ} {S : ℝ → ℝ}
    (h : ∀ y, Nearest L (mid z) y ↔ y = 0 ∨ y = z)
include h

variable [FiniteDimensional ℝ V] [DiscreteTopology L]

theorem cover (hn : z ∉ Q) (d : MixedCover R L Q K)
    (hr : CentralValues R z) (hk : TwiceRegular L K)
    (hi : (good L K).Infinite) : Deck.Normal R z := by
  obtain ⟨Y,dist,me,bo,co,ν,pr,di,P,k,wt,a,f,τ,ft,W,C,_,_,_,tr,_,hc,he,hs⟩ := d
  refine normal h hn hs tr hr (hk.multiply he) (hi.mono ?_)
  intro t ht
  refine ⟨ht.1,?_⟩
  change Radial L (liftedKernel k a f W t)
  rw [he t ht.1]
  exact Radial.mul hc.le ht.2

end Bisector
end
end PolarHeat
