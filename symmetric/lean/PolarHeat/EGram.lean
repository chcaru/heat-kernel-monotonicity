/-
Recover the metric E diagram from its fork and the given scale.
-/
import PolarHeat.EIndex

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

variable {n l i j : ℕ} {v : ℕ → V} {ρ : ℝ}

namespace Prong
open Exceptional

variable (h : Prong R q 2 l v b) (f : Frame R q)
include h f

theorem labeled_gram (he : ‖v 0‖^2 = 2*ρ) (i j : Fin (l+4)) :
    ⟪labeled v b i,labeled v b j⟫ = ρ * (cartan i j:ℝ) := by
  rw [labeled,labeled,cartan]
  by_cases hi : i.val = 1
  · rw [if_pos hi]
    by_cases hj : j.val = 1
    · have heq : i = j := Fin.ext (hi.trans hj.symm)
      rw [if_pos hj,if_pos heq,real_inner_self_eq_norm_sq,(h.extra_data f).1,he]
      norm_num;ring
    rw [if_neg hj,if_neg (show i ≠ j by omega),hi,h.side f he (slot_le _)]
    simp only [branch hj]
    split <;> norm_num
  rw [if_neg hi]
  by_cases hj : j.val = 1
  · rw [if_pos hj,if_neg (show i ≠ j by omega),hj,Bool.or_comm,real_inner_comm,h.side f he (slot_le _)]
    simp only [branch hi]
    split <;> norm_num
  rw [if_neg hj,h.gram f he (slot_le i) (slot_le j)]
  simp only [same_slot hi hj,bonded hi hj,Fin.val_inj]
  split_ifs <;> norm_num
  ring

def axes (ρ : ℝ) (v : ℕ → V) (b : V) (i : Fin (l+4)) := ρ⁻¹ • labeled v b i

theorem diagram (hp : 0 < ρ) (he : ‖v 0‖^2 = 2*ρ) :
    Diagram (n := l+4) ρ⁻¹ (axes ρ v b) := by
  refine ⟨by positivity,?_,?_⟩
  · apply top_unique
    rw [← f.span,Submodule.span_le]
    intro x hx
    obtain ⟨i,rfl⟩ := h.onto hx
    have hy := (space (axes (l := l) ρ v b)).smul_mem ρ (space_mem _ i)
    rwa [axes,smul_inv_smul₀ hp.ne'] at hy
  intro i j
  rw [axes,axes,real_inner_smul_left,real_inner_smul_right,h.labeled_gram f he]
  field_simp

end Prong

end
end PolarHeat.Dynkin
