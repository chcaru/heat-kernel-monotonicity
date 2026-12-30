/-
The subset sums of conjugates transform by left translation. Equal values are counted with their multiplicities.
-/
import PolarHeat.IntegralFixedValue

open Filter Finset Polynomial
open scoped Topology Nat

namespace PolarHeat.RationalTest
noncomputable section

variable {K : Type} [Field K] [CharZero K] {a b : K} {n d : ℕ} {p : ℤ[X]}

open scoped Classical
abbrev Index (K : Type) [Field K] [CharZero K] := Finset (K ≃ₐ[ℚ] K)

def subsum (a : K) (s : Index K) := ∑ σ ∈ s, σ a

lemma translate (a : K) (τ : K ≃ₐ[ℚ] K) (s : Index K) :
    subsum a ((Equiv.mulLeft τ).finsetCongr s) = τ (subsum a s) := by
  rw [subsum,subsum,map_sum]
  change (∑ σ ∈ s.map (Equiv.mulLeft τ).toEmbedding, σ a) = _
  rw [sum_map]
  rfl

variable [FiniteDimensional ℚ K]

def active (a : K) := univ.filter (fun s : Index K => subsum a s ≠ 0)
def zeros (a : K) := (univ.filter (fun s : Index K => subsum a s = 0)).card

theorem zeros_pos (a : K) : 0 < zeros a :=
  card_pos.mpr ⟨∅,by simp [subsum]⟩

lemma active_iff {s : Index K} : s ∈ active a ↔ subsum a s ≠ 0 := by simp [active]

lemma active_stable (a : K) (τ : K ≃ₐ[ℚ] K) (s : Index K) :
    s ∈ active a ↔ (Equiv.mulLeft τ).finsetCongr s ∈ active a := by
  rw [active_iff,active_iff,translate,EmbeddingLike.map_ne_zero_iff]

end
end PolarHeat.RationalTest
