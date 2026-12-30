/-
Translate a chain of differences so that its vertices form orthogonal axes of the required scale.
-/
import PolarHeat.ShiftedChain
import PolarHeat.SignedMultiplicities

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

variable {n m l i j : ℕ} {v : ℕ → V} {ρ : ℝ}

namespace Plain
variable (h : Plain R q n v) (f : Frame R q)
include h f

omit h f in
theorem shift_pair (ha : ∀ i ≤ n, ⟪x,v i⟫ = -ρ * delta i 0) (hj : j ≤ n+1) :
    ⟪x,partials v j⟫ = ρ * (delta j 0 - 1) := by
  induction j with
  | zero => simp [partials_zero,delta]
  | succ j ih =>
    rw [partials_succ,inner_add_right,ih (by omega),ha j (by omega),show delta (j+1) 0 = 0 by simp [delta]]
    ring

theorem shifted_axes (he : ‖v 0‖^2 = 2*ρ) (hx : ‖x‖^2 = ρ)
    (ha : ∀ i ≤ n, ⟪x,v i⟫ = -ρ * delta i 0) :
    Equiaxial ρ 0 (Shifted (n := n) v x) := by
  have hp := pow_pos (norm_pos_iff.mpr (f.ne (h.vertex 0 (by omega)).1.1)) 2
  refine ⟨by linarith,?_⟩
  intro i j
  rw [Shifted,Shifted,inner_add_left,inner_add_right,inner_add_right,real_inner_self_eq_norm_sq,hx,
    real_inner_comm x (partials v i.val),shift_pair ha (by omega),shift_pair ha (by omega),
    h.point_pair f he (by omega) (by omega),delta_sym 0 j.val,
    show delta i.val j.val = delta i j by simp only [delta,Fin.val_inj]]
  ring

omit h f in
theorem edge_form (x : V) (hi : i ≤ n) :
    Signed.Form (Shifted (n := n) v x) (v i) := by
  exact Or.inr (Or.inr ⟨⟨i+1,by omega⟩,⟨i,by omega⟩,fun e => Nat.succ_ne_self i (congrArg Fin.val e),
    Or.inl (shifted_diff _ _ _ _).symm⟩)

end Plain

end
end PolarHeat.Dynkin
