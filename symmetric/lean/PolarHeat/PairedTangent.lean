/-
The tangent side of the sum of two root blocks is the sum of their tangent sides.
-/
import PolarHeat.TangentBlock

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Module Submodule
variable {F : Submodule ℝ T} (h : M.Flat F)

variable [FiniteDimensional ℝ T] {S : Submodule ℝ F} {x y : F} {i : M.Root F}

open Deck Real
variable {j : M.Root F}

theorem pair_partition (i j : M.Root F) :
    M.Partition h (block (M.roots h) i ⊔ block (M.roots h) j) := by
  intro k
  rcases M.block_partition h i k with hi|hi
  · exact Or.inl (Submodule.mem_sup_left hi)
  rcases M.block_partition h j k with hj|hj
  · exact Or.inl (Submodule.mem_sup_right hj)
  right
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  rw [inner_add_left,hi _ ha,hj _ hb,add_zero]

theorem pair_side (i j : M.Root F) :
    M.side (block (M.roots h) i ⊔ block (M.roots h) j) =
      M.tangentBlock h i ⊔ M.tangentBlock h j := by
  refine le_antisymm (fun z hz => ?_) (sup_le (M.side_mono le_sup_left) (M.side_mono le_sup_right))
  refine M.side_induction h (M.pair_partition h i j)
    (P := fun z => z ∈ M.tangentBlock h i ⊔ M.tangentBlock h j) ?_ ?_ ?_ hz
  · intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
    exact Submodule.mem_sup.mpr ⟨a,(M.side_axis h).mpr ha,b,(M.side_axis h).mpr hb,rfl⟩
  · intro k hk v hv
    rcases M.block_partition h i k with ha|ha
    · exact Submodule.mem_sup_left (M.side_root h ha hv)
    rcases M.block_partition h j k with hb|hb
    · exact Submodule.mem_sup_right (M.side_root h hb hv)
    obtain ⟨a,hx,b,hy,he⟩ := Submodule.mem_sup.mp hk
    have hn := inner_self_ne_zero (𝕜 := ℝ) |>.mpr (M.weight_ne h k)
    have ht : ⟪a+b,M.weight h k⟫ = 0 := by rw [inner_add_left,ha _ hx,hb _ hy,add_zero]
    exact (hn (he ▸ ht)).elim
  exact fun _ _ hx hy => Submodule.add_mem _ hx hy

end SymmetricPair
end
end PolarHeat
