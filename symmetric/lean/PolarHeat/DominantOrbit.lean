/-
A dominant integral weight dominates its entire orbit in simple-root coordinates.
-/
import PolarHeat.DominanceCone

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

open Dynkin
variable {U T : V ≃ₗᵢ[ℝ] V} {m n : ℕ}

theorem Word.lower (p : CentralForm R L) (f : Oriented R q)
    (hu : integerOn L u) (hd : Dominant R q u) (h : Word R q U n) :
    u - U u ∈ cone R q := by
  induction n using Nat.strong_induction_on generalizing U with
  | h n ih =>
    cases h with
    | one => exact (show u - u ∈ cone R q by simp)
    | @prepend T k x hx w =>
      rcases f.sign (w.inverse_root f hx.1.1) with hp|hn
      · have h₁ : 0 ≤ ⟪T u,x⟫ := by rw [T.inner_map_eq_flip];exact hd _ hp
        have h₂ := in_cone p (group.integral ⟨T,w.mem⟩ p hu) hx h₁
        change u - reflect x (T u) ∈ cone R q
        rw [reflect_eq,sub_sub_eq_add_sub,add_sub_right_comm]
        exact (cone R q).add_mem (ih k (by omega) w) h₂
      have hs : ⟪T⁻¹ x,q⟫ < 0 := by
        have he := hn.2
        rw [inner_neg_left] at he
        exact neg_pos.mp he
      obtain ⟨m,hm,hw⟩ := w.exchange f hx.1 hs
      exact ih m (by omega) hw

theorem Dominant.lower (hd : Dominant R q u) (p : CentralForm R L)
    (f : Oriented R q) (hu : integerOn L u) (g : group R) : u - g.val u ∈ cone R q := by
  obtain ⟨_,h⟩ := Word.exists_word f g
  exact h.lower p f hu hd

end
end PolarHeat.Harmonic
