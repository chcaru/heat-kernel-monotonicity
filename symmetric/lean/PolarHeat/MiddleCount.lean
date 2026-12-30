/-
Count every signed root exactly once, including the two middle sign patterns.
-/
import PolarHeat.SignedCount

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

theorem pair_count (he : i ≠ j) (hx : x = p i-p j ∨ x = p i+p j) :
    Signed.count p (atom x) = 1 := by
  have hn : ‖x‖^2 = 2*ρ := hx.elim (fun e => e.symm ▸ h.size he) (fun e => e.symm ▸ h.plus_sq he)
  have hs (k) : atom x (p k) = 0 := separate (by rw [hn,h.norm_sq]; linarith [h.pos])
  have hd (k) : atom x ((2:ℝ) • p k) = 0 := separate (by rw [hn,h.double_sq]; linarith [h.pos])
  have hm : middle p (atom x) = 2 := by
    rw [← h.counted he]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro l _
    split
    · subst l
      rw [sub_self]
      exact (separate (x := p i-p j) (y := 0) (by
        rw [h.size he,norm_zero,zero_pow (by decide)];linarith [h.pos])).symm
    rw [PDE.pair]
    rcases hx with rfl|rfl
    · rw [h.atom_cross he,add_zero]
    rename_i hl
    rw [atom_comm,h.atom_cross hl,zero_add,h.atom_plus he]
  rw [count_eval,hm]
  simp [hs,hd]

theorem once (hx : Form p x) : Signed.count p (atom x) = 1 := by
  rcases hx with ⟨i,rfl|rfl⟩|⟨_,⟨i,rfl|rfl⟩,rfl⟩|⟨i,j,hn,rfl|rfl|rfl⟩
  · exact h.axis_count _
  · rw [atom_neg,h.axis_count]
  · exact h.twice_count _
  · rw [smul_neg,atom_neg,h.twice_count]
  · exact h.pair_count hn (Or.inl rfl)
  · exact h.pair_count hn (Or.inr rfl)
  rw [atom_neg]
  exact h.pair_count hn (Or.inr rfl)

end Equiaxial

end
end PolarHeat.Dynkin
