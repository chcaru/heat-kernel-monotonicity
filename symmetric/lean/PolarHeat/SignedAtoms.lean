/-
Between different coordinate axes, equal-sign and opposite-sign roots are disjoint and have the same ordered counts.
-/
import PolarHeat.SignedContainment
import PolarHeat.DifferenceCounting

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

theorem coord_nonneg (i j : Fin m) : 0 ≤ ⟪p i,p j⟫ := by
  rw [h.gram,sub_zero]
  apply mul_nonneg h.pos.le
  unfold delta;split <;> norm_num

theorem injective : Function.Injective p := fun _ _ e =>
  Classical.byContradiction fun hn => h.ne hn (sub_eq_zero.mpr e)

theorem atom_axis (ht : t ≠ 0) (i j) :
    atom (t • p i) (t • p j) = if i = j then 1 else 0 := by
  by_cases e : i = j
  · simp [atom,e]
  have hu : p i ≠ -p j := by
    intro he
    have hk := h.ortho e
    rw [he,inner_neg_left,real_inner_self_eq_norm_sq,h.norm_sq] at hk
    linarith [h.pos]
  have hn : ¬(t • p i = t • p j ∨ t • p i = -(t • p j)) := by
    rw [← smul_neg,smul_right_inj ht,smul_right_inj ht]
    exact not_or.mpr ⟨h.injective.ne e,hu⟩
  simp [atom,hn,e]

theorem atom_cross (hne : i ≠ j) (k l) : atom (p i-p j) (p k+p l) = 0 := by
  have he : ¬(p i - p j = p k + p l ∨ p i - p j = -(p k + p l)) := by
    have hp := h.pos
    rintro (e|e)
    · have hh := h.pair i j j
      rw [e,inner_add_left] at hh
      simp only [delta,if_neg hne,if_true] at hh
      linarith [h.coord_nonneg k j,h.coord_nonneg l j]
    have hh := h.pair i j i
    rw [e,inner_neg_left,inner_add_left] at hh
    simp only [delta,if_neg hne.symm,if_true] at hh
    linarith [h.coord_nonneg k i,h.coord_nonneg l i]
  rw [atom,if_neg he]

theorem same_plus (he : p i+p j = p k+p l) : i = k ∧ j = l ∨ i = l ∧ j = k := by
  by_cases e : i = k
  · subst k;exact Or.inl ⟨rfl,h.injective (add_left_cancel he)⟩
  have hh : p i-p k = p l-p j := by
    rw [sub_eq_sub_iff_add_eq_add,he,add_comm (p k)]
  obtain ⟨h1,h2⟩ := h.identify e hh
  exact Or.inr ⟨h1,h2.symm⟩

theorem atom_plus (hne : i ≠ j) (k l) :
    atom (p i+p j) (p k+p l) = atom (p i-p j) (p k-p l) := by
  have hn : p i+p j ≠ -(p k+p l) := by
    intro e
    have he := congrArg (fun z : V => ⟪p i,z⟫) e
    simp only [inner_neg_right,inner_add_right,real_inner_self_eq_norm_sq,h.norm_sq,h.ortho hne] at he
    linarith [h.pos,h.coord_nonneg i k,h.coord_nonneg i l]
  have iff' : (p i+p j = p k+p l ∨ p i+p j = -(p k+p l)) ↔
      (p i-p j = p k-p l ∨ p i-p j = -(p k-p l)) := by
    rw [or_iff_left hn,neg_sub]
    constructor
    · intro hh
      rcases h.same_plus hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
    rintro (e|e)
    · obtain ⟨rfl,rfl⟩ := h.identify hne e; rfl
    obtain ⟨rfl,rfl⟩ := h.identify hne e; exact add_comm ..
  unfold atom
  split_ifs <;> tauto

end Equiaxial

end
end PolarHeat.Dynkin
