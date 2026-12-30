/-
No nonzero Weyl orbit lies in a root hyperplane in an irreducible system.
-/
import PolarHeat.AlcoveFolding

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

open Dynkin
variable {U T : V ≃ₗᵢ[ℝ] V} {m n : ℕ}

namespace Alcove

variable [Fintype ι]

/-- Orthogonality to a Weyl orbit propagates along the nonorthogonality graph. -/
theorem orbit_detects (f : Dynkin.System R) {i : ι}
    (h : ∀ g : group R, ⟪g.val x,(R i).a⟫ = 0) : x = 0 := by
  let B := fun j => ∀ g : group R, ⟪g.val x,(R j).a⟫ = 0
  have step (a b : ι) (h : ⟪(R a).a,(R b).a⟫ ≠ 0) (ha : B a) : B b := by
    intro g
    have hh := ha (generator R b * g)
    change ⟪reflect (R b).a (g.val x),(R a).a⟫ = 0 at hh
    rw [reflected,inner_sub_left,ha g,real_inner_smul_left,corootOf,real_inner_smul_left,
      real_inner_comm (R a).a (R b).a,zero_sub,neg_eq_zero] at hh
    have hp := norm_pos_iff.mpr (f.nz b)
    exact (mul_eq_zero.mp hh).resolve_right (mul_ne_zero (by positivity) h)
  have prop (a b : ι) (hh : Deck.linked R a b) : B a ↔ B b := by
    induction hh with
    | rel a b r => exact ⟨step a b r,step b a (by rwa [real_inner_comm])⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ij => exact ih.trans ij
  have zero (v : V) (hv : v ∈ Deck.curved R) : ⟪x,v⟫ = 0 := by
    induction hv using Submodule.span_induction with
    | zero => simp
    | mem _ hv =>
      obtain ⟨j,rfl⟩ := hv
      exact (prop i j (f.join i j)).mp h 1
    | add _ _ _ _ ha hb => rw [inner_add_right,ha,hb,add_zero]
    | smul c _ _ ha => rw [real_inner_smul_right,ha,mul_zero]
  exact inner_self_eq_zero.mp (zero x (by rw [f.full]; exact Submodule.mem_top))

end Alcove

end
end PolarHeat.Harmonic
