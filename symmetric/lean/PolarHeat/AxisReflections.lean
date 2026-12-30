/-
The single, doubled and sum roots also act by signed coordinate permutations.
-/
import PolarHeat.SignedOrbits

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

variable {m : ℕ} {p : Fin m → V} {ρ t : ℝ} {i j k l : Fin m}

open Signed
namespace Equiaxial
variable (h : Equiaxial ρ 0 p)
include h

theorem norm_sq (i) : ‖p i‖^2 = ρ := by
  rw [← real_inner_self_eq_norm_sq,h.gram]; simp [delta]

theorem ortho (he : i ≠ j) : ⟪p i,p j⟫ = 0 := by
  rw [h.gram]; simp [delta,he]

theorem axis_ne (i) : p i ≠ 0 := by
  intro e
  have hs := h.norm_sq i
  rw [e,norm_zero,zero_pow (by decide)] at hs
  exact h.pos.ne hs

theorem axis (ht : t ≠ 0) (i k : Fin m) :
    reflect (t • p i) (p k) = if k = i then -p k else p k := by
  have hp := h.pos
  rw [reflect_eq,height_eq,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,h.norm_sq,
    real_inner_smul_right,smul_smul]
  split
  · subst k
    rw [real_inner_self_eq_norm_sq,h.norm_sq,show 2*(t*ρ) / (t^2 * ρ) * t = 2 by field_simp]
    module
  rename_i e
  rw [h.ortho e]
  simp

theorem plus_sq (hne : i ≠ j) : ‖p i+p j‖^2 = 2*ρ := by
  rw [norm_add_sq_real,h.norm_sq,h.norm_sq,h.ortho hne]
  ring

theorem double_sq (i : Fin m) : ‖(2:ℝ) • p i‖^2 = 4*ρ := by
  rw [norm_smul,mul_pow,Real.norm_of_nonneg two_pos.le,h.norm_sq]
  ring

theorem exchange (hne : i ≠ j) (k : Fin m) : reflect (p i+p j) (p k) =
    if k = i ∨ k = j then -p (Equiv.swap i j k) else p k := by
  rw [reflect_eq,height_eq,h.plus_sq hne,inner_add_right]
  have hp := h.pos
  by_cases e : k = i
  · subst k
    rw [if_pos (Or.inl rfl),Equiv.swap_apply_left,real_inner_self_eq_norm_sq,h.norm_sq,
      h.ortho hne,add_zero,div_self (by positivity),one_smul]
    abel
  by_cases e' : k = j
  · subst k
    rw [if_pos (Or.inr rfl),Equiv.swap_apply_right,real_inner_self_eq_norm_sq,h.norm_sq,
      h.ortho hne.symm,zero_add,div_self (by positivity),one_smul]
    abel
  rw [if_neg (not_or.mpr ⟨e,e'⟩),h.ortho e,h.ortho e']
  simp

end Equiaxial

end
end PolarHeat.Dynkin
