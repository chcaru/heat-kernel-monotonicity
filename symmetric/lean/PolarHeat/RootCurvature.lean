/-
Reflection invariance makes each root a positive eigenvector, including the nonreduced systems.
-/
import PolarHeat.RootCovariance

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Deck
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L H Q : Submodule ℤ V} {i j k : ι} {x y z : V}

namespace Curved

variable (p : Periods R L Q) (w : Weyl R)
include p w

theorem root (i : ι) :
    ∃ r : ℝ, 0 < r ∧ curvature R (R i).a = r • (R i).a := by
  let a := (R i).a
  let T := (Mirror.mk a 0).linear
  have ha : a ≠ 0 := p.nz i
  have ht : T a = -a := by
    have hn : ‖a‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr ha)
    simp only [T,Mirror.linear_eq,real_inner_self_eq_norm_sq,mul_div_cancel_right₀ _ hn,two_smul]
    abel
  have hh : Normal R a := by
    intro v hv
    have he : T v = v := by simp [T,Mirror.linear_eq,inner_eq_zero_symm.mp hv]
    have h := invariant (w i) a v
    change ⟪curvature R (T a),T v⟫ = _ at h
    rw [he,ht,symmetric,symmetric R a v,inner_neg_right] at h
    rw [symmetric]
    linarith
  obtain ⟨r,hr⟩ := hh.parallel ha
  refine ⟨r,?_,hr⟩
  have hm := p.positive (show touched R a i from inner_self_ne_zero.mpr ha)
  rw [hr,real_inner_smul_left,real_inner_self_eq_norm_sq] at hm
  exact pos_of_mul_pos_left hm (sq_nonneg _)

end Curved
end
end PolarHeat.Deck
