/-
The unweighted classical pattern uses the ordinary sign pairs and the optional single or doubled axes.
-/
import PolarHeat.UnweightedDifferences
import PolarHeat.SignedMultiplicities
import PolarHeat.AxisReading
import PolarHeat.SignedSupport
import PolarHeat.RawSimplex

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

/-- Type B, C, D or BC without multiplicities. In dimensions two and three
require at least one axial family. D₃ is read as A₃. -/
structure Pattern (S : Set V) (b : Fin (n+1) → V) : Prop where
  rank : 1 ≤ n
  small : n ≤ 2 → b 0 ∈ S ∨ (2:ℝ) • b 0 ∈ S
  edges : ∀ i j, i ≠ j → b i-b j ∈ S
  sums : ∀ i j, i ≠ j → b i+b j ∈ S
  all : ∀ x ∈ S, Form b x

theorem pattern_bound (d : ClassicalType.Family ρ s l M b R) (h : Arrangement R)
    (hx : x ∈ roots R) : Form (rescale ρ ∘ b) x := by
  let a := rescale ρ ∘ b
  let T := fun z => z = 0 ∨ Form a z
  have ha : ∀ z, T z → T (-z) := by
    rintro _ (rfl|hz)
    · exact Or.inl neg_zero
    exact Or.inr hz.neg
  have he : RootTest T := ⟨Or.inl rfl,fun z => ⟨fun hz => by simpa using ha _ hz,ha z⟩⟩
  have hm : ∀ i, T (R i).a := by
    apply (d.check h.toSimple he).mpr
    refine ⟨fun _ i => Or.inr (Or.inl ⟨_,Or.inl rfl⟩),fun _ i =>
      Or.inr (Or.inr (Or.inl ⟨_,⟨i,Or.inl rfl⟩,rfl⟩)),?_⟩
    intro i j hn
    exact ⟨Or.inr (Or.inr (Or.inr ⟨i,j,hn,Or.inl (smul_sub ..)⟩)),
      Or.inr (Or.inr (Or.inr ⟨i,j,hn,Or.inr (Or.inl (smul_add ..))⟩))⟩
  have ht : T x := by
    obtain ⟨i,rfl|rfl⟩ := hx
    · exact hm i
    exact ha _ (hm i)
  exact ht.resolve_left (h.ne hx)

end Signed
end
end PolarHeat.Dynkin
