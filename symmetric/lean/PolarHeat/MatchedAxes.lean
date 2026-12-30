/-
The regular and free loci, phases and remote axes under a root match.
-/
import PolarHeat.MatchedRoots
import PolarHeat.RootBlocks
import PolarHeat.Transverse

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {A : V ≃ₗᵢ[ℝ] W} {Λ : Submodule ℤ V} {L : Submodule ℤ W}
    {X : Type} [MetricSpace X]

variable {ι κ : Type} [Fintype ι] [Fintype κ] {Q : ι → Factor V} {P : κ → Factor W}
open Deck
namespace JacobiFrame.RootMatch
variable (r : RootMatch Q P A)
include r

omit [Fintype ι] [Fintype κ] in
theorem phase (x : V) (i : ι) : (P (r.index i)).phase (A x) = (Q i).phase x ∨
    (P (r.index i)).phase (A x) = -(Q i).phase x := by
  unfold Factor.phase
  rcases r.sign i with he|he
  · exact Or.inl (by rw [← he,A.inner_map_map])
  right
  rw [neg_eq_iff_eq_neg.mp he.symm,inner_neg_left,A.inner_map_map,mul_neg]

omit [Fintype ι] [Fintype κ] in
theorem regular {x : V} (h : Regular Q x) : Regular P (A x) := by
  intro j
  obtain ⟨i,rfl⟩ := r.index.surjective j
  change sinc ((P (r.index i)).phase (A x)) ≠ 0
  rcases r.phase x i with he|he
  · rw [he]
    exact h i
  rw [he,sinc_neg]
  exact h i

omit [Fintype ι] [Fintype κ] in
theorem free {x : V} (h : Free Q x) : Free P (A x) := by
  intro j
  obtain ⟨i,rfl⟩ := r.index.surjective j
  unfold Factor.Singular
  rcases r.phase x i with he|he
  · rw [he]
    exact h i
  rw [he,sin_neg,neg_eq_zero]
  exact h i

omit [Fintype ι] [Fintype κ] in
theorem signed_axis (i : ι) :
    A (Deck.axis Q i) = Deck.axis P (r.index i) ∨ A (Deck.axis Q i) = -Deck.axis P (r.index i) := by
  unfold Deck.axis
  rw [map_smul,← A.norm_map (Q i).a]
  rcases r.sign i with h|h
  · exact Or.inl (by rw [h])
  exact Or.inr (by rw [h,norm_neg,smul_neg])
end JacobiFrame.RootMatch
end
end PolarHeat
