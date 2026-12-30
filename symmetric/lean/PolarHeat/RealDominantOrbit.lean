/-
Real dominant orbits, with no integrality condition on either vector.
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

theorem word_max (f : Oriented R q) (hd : Dominant R q u) (hv : Dominant R q v)
    (h : Word R q U n) : ⟪v,U u⟫ ≤ ⟪v,u⟫ := by
  induction n using Nat.strong_induction_on generalizing U with
  | h n ih =>
    cases h with
    | one => exact le_rfl
    | @prepend T k x hx w =>
      rcases f.sign (w.inverse_root f hx.1.1) with hp|hn
      · have h₁ : 0 ≤ ⟪T u,x⟫ := by rw [T.inner_map_eq_flip];exact hd _ hp
        have h₂ : 0 ≤ height x (T u) := by rw [height_eq];positivity
        change ⟪v,reflect x (T u)⟫ ≤ ⟪v,u⟫
        rw [reflect_eq,inner_sub_right,real_inner_smul_right]
        exact (sub_le_self _ (mul_nonneg h₂ (hv _ hx.1))).trans (ih k (by omega) w)
      have hs : ⟪T⁻¹ x,q⟫ < 0 := by
        have he := hn.2
        rw [inner_neg_left] at he
        exact neg_pos.mp he
      obtain ⟨m,hm,hw⟩ := w.exchange f hx.1 hs
      exact ih m (by omega) hw

theorem orbit_max (f : Oriented R q) (hu : Dominant R q u) (hv : Dominant R q v)
    (hx : x ∈ orbit R u) : ⟪v,x⟫ ≤ ⟪v,u⟫ := by
  obtain ⟨g,rfl⟩ := hx
  obtain ⟨n,w⟩ := Word.exists_word f g
  exact word_max f hu hv w

theorem orbit_unique (f : Oriented R q) (hu : Dominant R q u) (hv : Dominant R q v)
    (h : v ∈ orbit R u) : v = u := by
  have he := orbit_max f hu hv h
  have hn : ‖v‖ = ‖u‖ := by obtain ⟨g,rfl⟩ := h;exact g.val.norm_map _
  rw [real_inner_self_eq_norm_sq] at he
  rw [← sub_eq_zero,← norm_eq_zero,← sq_eq_zero_iff]
  apply le_antisymm _ (sq_nonneg _)
  rw [norm_sub_sq_real]
  rw [hn] at he ⊢
  linarith

end Alcove

end
end PolarHeat.Harmonic
