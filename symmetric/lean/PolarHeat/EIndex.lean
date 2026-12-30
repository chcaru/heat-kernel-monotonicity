/-
Place the length-two arm and the extra leaf at the indices of the E-series certificates.
-/
import PolarHeat.ForkGram
import PolarHeat.CartanRoots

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

def slot (i : ℕ) := if i = 0 then 0 else i-1

def labeled (v : ℕ → V) (b : V) (i : Fin (l+4)) := if i.val = 1 then b else v (slot i.val)

theorem slot_le (i : Fin (l+4)) : slot i.val ≤ 2+l := by unfold slot;split <;> omega

theorem same_slot (hi : i ≠ 1) (hj : j ≠ 1) : slot i = slot j ↔ i = j := by
  unfold slot
  split_ifs <;> omega

theorem bonded (hi : i ≠ 1) (hj : j ≠ 1) :
    (bond i j || bond j i) = true ↔ slot i+1 = slot j ∨ slot j+1 = slot i := by
  simp [bond,slot];split_ifs <;> simp_all <;> omega

theorem branch (_hj : j ≠ 1) :
    (bond 1 j || bond j 1) = true ↔ slot j = 2 := by
  simp [bond,slot];split_ifs <;> simp_all

variable (h : Prong R q 2 l v b)
include h
omit [Fintype ι]

theorem labels (i : Fin (l+4)) : labeled v b i ∈ base R q := by
  rw [labeled];split
  · exact h.extra
  exact h.vertex _ (slot_le i)

theorem onto (hx : x ∈ base R q) : ∃ i : Fin (l+4), labeled v b i = x := by
  rcases h.full x hx with rfl|⟨i,hi,rfl⟩
  · exact ⟨⟨1,by omega⟩,rfl⟩
  by_cases e : i = 0
  · subst i; exact ⟨⟨0,by omega⟩,rfl⟩
  exact ⟨⟨i+1,by omega⟩,by simp [labeled,slot,e]⟩

end Prong

end
end PolarHeat.Dynkin
