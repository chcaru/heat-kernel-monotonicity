/-
Package the weighted signed coordinate system and isolate the three-dimensional tie.
-/
import PolarHeat.MiddleCount
import PolarHeat.LineCoordinates

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

variable {m : ℕ} {p : Fin m → V} {ρ t : ℝ} {i j k l : Fin m}

namespace Signed

structure Data (R : ι → Factor V) (ρ s l M : ℝ) (p : Fin m → V) : Prop extends Equiaxial ρ 0 p where
  full : space p = ⊤
  axes : ∀ i, mult R (p i) = s
  twice : ∀ i, mult R ((2:ℝ) • p i) = l
  diff : ∀ i j, i ≠ j → mult R (p i-p j) = M
  plus : ∀ i j, i ≠ j → mult R (p i+p j) = M
  bound : ∀ x ∈ roots R, Form p x

/-- The geometric multiplicity question needed only in the three-coordinate tie. -/
def Tie (R : ι → Factor V) : Prop := ∀ {ρ M : ℝ} {p : Fin 3 → V},
    0 < M → Data R ρ (2*M) 0 M p → M = 1

namespace Data
variable {s u M : ℝ} (h : Data R ρ s u M p)
include h

theorem mid (g : V → ℝ) :
    middle p (fun x => mult R x * g x) = M * middle p g := by
  unfold middle
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  split
  · rw [mul_zero]
  rename_i e
  rw [PDE.pair,PDE.pair,h.diff _ _ e,h.plus _ _ e,mul_add]

theorem formula {g : V → ℝ} (hg : Function.Even g) :
    mass R g = s * (∑ i, g (p i)) + u * (∑ i, g ((2:ℝ) • p i)) +
      M/2 * middle p g := by
  have ht : ∀ x ∈ roots R, count p (atom x) = 1 := fun x hx => h.once (h.bound _ hx)
  rw [rows _ ht hg,count_eval,h.mid]
  simp only [h.axes,h.twice,← mul_sum]
  ring
end Data

theorem Data.family {n : ℕ} {p : Fin (n+1) → V} {s u M : ℝ}
    (h : Data R ρ s u M p) (f : System R) (t : Tie R) (hm : 0 < M)
    (hn : 1 ≤ n) (h2 : n ≤ 2 → 0 < s ∨ 0 < u) : Nonempty (Cartan R) := by
  have hr : ClassicalType.Range n s u M := by
    refine ⟨hn,h2,?_⟩
    rintro rfl rfl rfl
    exact t hm h
  have hs : 0 ≤ s := (h.axes 0) ▸ f.nonneg _
  have hl : 0 ≤ u := (h.twice 0) ▸ f.nonneg _
  refine ⟨.signed (s := s) (l := u) (m := M)
    ⟨chart h.pos h.norm_sq (fun _ _ => h.ortho) h.full,hr,hs,hl,hm,?_⟩⟩
  have he : rescale ρ⁻¹ ∘ dualAxes ρ p = p := funext (recover h.pos p)
  rw [he]
  exact fun _ => h.formula

end Signed

end
end PolarHeat.Dynkin
