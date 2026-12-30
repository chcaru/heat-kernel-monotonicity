/-
Difference roots act as transpositions in either the simplex or the orthogonal model.
-/
import PolarHeat.CenteredSimplex
import PolarHeat.CrystallographicRoots

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

variable {m : ℕ} {p : Fin m → V} {ρ t : ℝ} {i j k l : Fin m}

/-- The off-diagonal Gram shift is constant, either zero or the trace correction. -/
structure Equiaxial (ρ t : ℝ) (p : Fin m → V) : Prop where
  pos : 0 < ρ
  gram : ∀ i j, ⟪p i,p j⟫ = ρ * (delta i j - t)

namespace Equiaxial
variable (h : Equiaxial ρ t p)
include h

theorem pair (i j k) : ⟪p i - p j,p k⟫ = ρ * (delta i k - delta j k) := by
  rw [inner_sub_left,h.gram,h.gram]
  ring

theorem size (hne : i ≠ j) : ‖p i - p j‖^2 = 2*ρ := by
  rw [← real_inner_self_eq_norm_sq,inner_sub_right,h.pair,h.pair]
  simp [delta,hne,hne.symm]
  ring

theorem ne (hne : i ≠ j) : p i - p j ≠ 0 := by
  intro he
  have e := h.size hne
  rw [he,norm_zero,zero_pow (by decide)] at e
  linarith [h.pos]

theorem swap (hne : i ≠ j) (k) : reflect (p i-p j) (p k) = p (Equiv.swap i j k) := by
  have hp := h.pos
  rw [reflect_eq,height_eq,h.size hne,real_inner_comm (p i-p j),h.pair]
  by_cases e : k = i
  · subst k
    rw [Equiv.swap_apply_left,show delta i i = 1 by simp [delta],show delta j i = 0 by simp [delta,hne.symm],
      sub_zero,mul_one,div_self (by positivity),one_smul]
    abel
  by_cases e' : k = j
  · subst k
    rw [Equiv.swap_apply_right,show delta j j = 1 by simp [delta],show delta i j = 0 by simp [delta,hne],
      show 2 * (ρ * (0-1)) / (2*ρ) = -1 by field_simp;ring,neg_one_smul]
    abel
  rw [Equiv.swap_apply_of_ne_of_ne e e']
  simp [delta,Ne.symm e,Ne.symm e']

theorem identify (hne : i ≠ j) (he : p i - p j = p k - p l) : i = k ∧ j = l := by
  have he' (a) : delta i a - delta j a = delta k a - delta l a := by
    apply mul_left_cancel₀ h.pos.ne'
    rw [← h.pair,← h.pair,he]
  have hi := he' i
  have hj := he' j
  simp only [delta,if_true,if_neg hne,if_neg hne.symm] at hi hj
  constructor
  · by_contra ne
    rw [if_neg (Ne.symm ne)] at hi
    split at hi <;> linarith
  by_contra ne
  rw [if_neg (Ne.symm ne)] at hj
  split at hj <;> linarith

end Equiaxial

end
end PolarHeat.Dynkin
