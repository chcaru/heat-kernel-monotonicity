/-
Both F4 groups coincide term by term with the signed coordinate sums.
-/
import PolarHeat.FGridChecks
import PolarHeat.FourSupport

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

namespace Grid
open Exceptional
variable {n : ℕ} {u : Fin n → V} {w α β τ : Row n} {ρ : ℝ}
    {B D S T : List (Row n)}

namespace F4
variable {A A' C D' : V}

theorem four (A B C D : V) (i j k l : ℤ) :
    combine ![A,B,C,D] ![i,j,k,l] = (i:ℝ) • A + (j:ℝ) • B + (k:ℝ) • C + (l:ℝ) • D := by
  simp [combine,Fin.sum_univ_four]

theorem small (A B C D : V) (g : V → ℝ) :
    total ![A,B,C,D] short g = Four.short A B C D g := by
  simp [total,short,four,Four.short,PDE.pair,sub_eq_add_neg,add_assoc]

set_option maxHeartbeats 600000 in
theorem large (A B C D : V) (g : V → ℝ) :
    total ![A,B,C,D] long g = Four.long A B C D g := by
  simp [total,long,four,Four.long,PDE.pair,sub_eq_add_neg,add_assoc,add_comm,add_left_comm]

theorem weights (h : Model R q ρ metric ![A,A',C,D'] simples) :
    ∃ s l : ℝ, 0 < s ∧ 0 < l ∧ ∀ g : V → ℝ, Function.Even g →
      mass R g = s * Four.short A A' C D' g + l * Four.long A A' C D' g := by
  refine ⟨_,_,h.positive verified.low verified.first (α := ![0,1,-1,0])
    (by decide +kernel) (by decide +kernel),h.positive verified.high verified.last (α := ![0,0,0,2])
    (by decide +kernel) (by decide +kernel),?_⟩
  intro g hg
  rw [h.sum verified hg,small,large]

end F4

end Grid

end
end PolarHeat.Dynkin
