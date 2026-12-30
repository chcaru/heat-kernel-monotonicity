/-
Dominance is measured in the integral monoid on the indecomposable positive roots.
-/
import PolarHeat.WordExchange

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

open Dynkin
variable {U T : V ≃ₗᵢ[ℝ] V} {m n : ℕ}

/-- Dominance for the chamber containing the regular height q. -/
def Dominant (R : ι → Factor V) (q u : V) : Prop :=
  ∀ a ∈ pos R q, 0 ≤ ⟪u,a⟫

/-- Nonnegative integral combinations of the simple roots. -/
def cone (R : ι → Factor V) (q : V) := Submodule.span ℕ (base R q)

lemma Word.mem (h : Word R q U n) : U ∈ group R := by
  induction h with
  | one => exact (group R).one_mem
  | @prepend T k x hx _ ih =>
    refine (group R).mul_mem ?_ ih
    obtain ⟨i,he⟩ := hx.1.1
    rcases he with rfl|rfl
    · exact (generator R i).property
    rw [ClassicalType.Band.neg_reflect]
    exact (generator R i).property

lemma root_height (p : CentralForm R L) (hu : integerOn L u) (ha : a ∈ roots R) :
    ∃ m : ℤ, height a u = m := by
  obtain ⟨i,rfl|rfl⟩ := ha
  · exact hu _ (coroot_le.mp p.lower i)
  obtain ⟨n,hn⟩ := hu _ (coroot_le.mp p.lower i)
  exact ⟨-n,by simp [height,corootOf,← hn]⟩

lemma in_cone (p : CentralForm R L) (hu : integerOn L u)
    (ha : a ∈ base R q) (he : 0 ≤ ⟪u,a⟫) :
    height a u • a ∈ cone R q := by
  obtain ⟨k,hk⟩ := root_height p hu ha.1.1
  have hp : 0 ≤ height a u := by rw [height_eq];positivity
  have hn : 0 ≤ k := by exact_mod_cast (hk ▸ hp : (0:ℝ) ≤ k)
  rw [hk,← Int.toNat_of_nonneg hn,Int.cast_natCast,Nat.cast_smul_eq_nsmul]
  exact (cone R q).smul_mem k.toNat (Submodule.subset_span ha)

end
end PolarHeat.Harmonic
