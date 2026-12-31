/-
Read the B, C, D and BC entries by membership of actual roots and equality of the period lattice.
-/
import PolarHeat.AutoSignedWeights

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
variable {n : ℕ} {b : Fin (n+1) → V} {s l M : ℝ}

/-- In rank two all forms work. The other exceptions to the cubic
condition are D₄ and the nonreduced system, where all forms work. -/
def Positive (S : Set V) (ρ : ℝ) (b : Fin (n+1) → V) (L : Submodule ℤ V) :=
  let u := rescale ρ (b 0)
  n+1 = 2 ∨ (n+1 = 4 ∧ u ∉ S ∧ (2:ℝ) • u ∉ S) ∨
    (u ∈ S ∧ (2:ℝ) • u ∈ S) ∨ L = Submodule.span ℤ (Set.range b)

theorem Pattern.read (g : ClassicalType.Chart ρ b) (h : System R) (t : Tie R)
    (c : CentralForm R L) (d : Pattern (roots R) (rescale ρ ∘ b)) :
    ∃ a : Cartan R, a.Listed L ↔ Positive (roots R) ρ b L := by
  obtain ⟨M,f⟩ := d.family g h t
  let u := rescale ρ (b 0)
  refine ⟨.signed f,?_⟩
  have e (x : V) : mult R x = 0 ↔ x ∉ roots R :=
    ⟨fun he hx => (h.active.mpr hx).ne' he,Arrangement.zero⟩
  simp only [Cartan.Listed,ClassicalType.Listed,Positive,e,cube]
  have hc (ha : u ∈ roots R) (hb : (2:ℝ) • u ∈ roots R) :
      L = Submodule.span ℤ (Set.range b) :=
    le_antisymm ((f.model c).single (h.active.mpr ha)) ((f.model c).doubled (h.active.mpr hb))
  have he : n+1 = 2 ↔ n = 1 := by omega
  have hf : n+1 = 4 ↔ n = 3 := by omega
  rw [he,hf]
  exact or_congr_right (or_congr_right ⟨Or.inr,fun hh => hh.elim (fun h => hc h.1 h.2) id⟩)

end Signed
end
end PolarHeat.Dynkin
