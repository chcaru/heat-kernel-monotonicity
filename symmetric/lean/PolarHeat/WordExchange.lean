/-
A reversed positive root permits the deletion of a letter from a simple-reflection word.
-/
import PolarHeat.SimpleWords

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

namespace Word
variable (f : Oriented R q)
include f

theorem inverse_root (h : Word R q U n) (ha : a ∈ roots R) :
    U⁻¹ a ∈ roots R := by
  induction h generalizing a with
  | one => exact ha
  | prepend hx _ ih =>
    rw [mul_inv_rev,refl_inv]
    exact ih (f.closed hx.1.1 ha)

theorem exchange (h : Word R q U n) (ha : a ∈ pos R q) (hn : ⟪U⁻¹ a,q⟫ < 0) :
    ∃ m < n, Word R q (reflect a * U) m := by
  induction h generalizing a with
  | one => exact False.elim (ha.2.not_ge hn.le)
  | @prepend T k x hx h ih =>
    rw [mul_inv_rev,refl_inv] at hn
    rcases f.sign (f.closed hx.1.1 ha.1) with hp|hp
    · obtain ⟨m,hm,w⟩ := ih hp hn
      rw [← mul_assoc,refl_exchange a x,mul_assoc]
      exact ⟨m+1,Nat.succ_lt_succ hm,prepend hx w⟩
    have e : reflect a = reflect x := by
      rcases f.reversal hx ha hp with rfl|rfl
      · rfl
      exact refl_double _
    rw [e,← mul_assoc,refl_square,one_mul]
    exact ⟨k,Nat.lt_succ_self _,h⟩

end Word

end
end PolarHeat.Harmonic
