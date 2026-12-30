/-
The two-sheet limit forces the curvature vector normal to the facet. Infinite good sets suffice.
-/
import PolarHeat.BisectorExpansion
import PolarHeat.CurvatureSupport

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

theorem obstruction (hnz : z ≠ 0)
    (hk : TwiceRegular L K) (hs : TwoSheets R S K z)
    (hr : CentralValues R z) (hv : ⟪v,z⟫ = 0) (ho : ⟪curvature R z,v⟫ ≠ 0) :
    (good L K).Finite := by
  obtain ⟨_,D,hD⟩ := hk.mixed (mid z) v z
  have hn : -‖z‖ ^ 2 * amp R (mid z) * ⟪curvature R z,v⟫ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hnz))) (exp_pos _).ne') ho
  refine (D.finite_zeros ?_).subset ?_
  · filter_upwards [(hs.limit hr hv).eventually_ne hn, self_mem_nhdsWithin] with t ht hp
    intro he
    rw [hD t hp, he, mul_zero, mul_zero] at ht
    exact ht rfl
  intro t ht
  exact ⟨ht.1, (hD t ht.1).symm.trans
    (facet_hessian h hv (hk.smooth t ht.1) (hk.periodic t ht.1) ht.2)⟩

theorem normal [DiscreteTopology Q] [Fintype τ]
    (hn : z ∉ Q) (p : SheetExpansion Q R weight G) (tr : Transversal L Q W)
    (hr : CentralValues R z) (hk : TwiceRegular L (totalKernel G W))
    (hi : (good L (totalKernel G W)).Infinite) : Deck.Normal R z := by
  have hnz : z ≠ 0 := fun e => hn (e.symm ▸ Q.zero_mem)
  exact fun _ hv => by_contra fun he => hi (obstruction h hnz hk
    (two h tr.sub hn p tr) hr hv he)

end Bisector
end
end PolarHeat
