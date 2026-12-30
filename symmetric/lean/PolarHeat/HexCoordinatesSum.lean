/-
In the rank-two grids the two checked sums are the short and long hexagons.
-/
import PolarHeat.HexGridChecks
import PolarHeat.TriangularTypes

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

variable {A B' C D' : V}

theorem two (A B : V) (i j : ℤ) : combine ![A,B] ![i,j] = (i:ℝ) • A + (j:ℝ) • B := by
  simp [combine,Fin.sum_univ_two]

theorem long₂ (A B : V) (g : V → ℝ) :
    total ![A,B] A2.long g = longHex A B g := by
  simp [total,A2.long,two,longHex,PDE.pair,sub_eq_add_neg]

theorem short₂ (A B : V) (g : V → ℝ) :
    total ![A,B] G2.short g = shortHex A B g := by
  simp [total,G2.short,two,shortHex,PDE.pair,sub_eq_add_neg]

namespace A2
theorem weights (h : Model R q ρ metric ![A,B'] simples) :
    ∃ s l : ℝ, 0 ≤ s ∧ 0 < l ∧ ∀ g : V → ℝ, Function.Even g →
      mass R g = s * shortHex A B' g + l * longHex A B' g := by
  refine ⟨0,_,le_rfl,h.positive verified.high verified.last (α := ![2,0])
    (by decide +kernel) (by decide +kernel),?_⟩
  intro g hg
  rw [h.sum verified hg,← long₂]
  simp [short,total]

end A2

namespace G2
theorem weights (h : Model R q ρ metric ![A,B'] simples) :
    ∃ s l : ℝ, 0 ≤ s ∧ 0 < l ∧ ∀ g : V → ℝ, Function.Even g →
      mass R g = s * shortHex A B' g + l * longHex A B' g := by
  refine ⟨mult R (combine ![A,B'] shortTop),_,h.frame.nonneg _,h.positive verified.high verified.last (α := ![2,0])
    (by decide +kernel) (by decide +kernel),?_⟩
  intro g hg
  rw [h.sum verified hg,short₂,← long₂]
  rfl
end G2

end Grid

end
end PolarHeat.Dynkin
