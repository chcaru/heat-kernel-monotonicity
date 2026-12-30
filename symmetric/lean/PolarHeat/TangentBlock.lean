/-
A root component determines a tangent summand. For an isolated root this consists of its axis and a single joint space.
-/
import PolarHeat.SideSummand
import PolarHeat.IsolatedRoots
import PolarHeat.RootFrame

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

def tangentBlock (h : M.Flat F) (i : M.Root F) := M.side (block (M.roots h) i)

theorem in_block (hi : linked (M.roots h) i j) :
    M.weight h j ∈ block (M.roots h) i := by
  rw [← M.normalization]
  exact Submodule.smul_mem _ _ hi.mem

theorem block_partition (i : M.Root F) : M.Partition h (block (M.roots h) i) := by
  intro j
  by_cases hl : linked (M.roots h) i j
  · exact .inl (M.in_block h hl)
  exact .inr fun _ hx => block_orthogonal hl hx (M.in_block h (linked.refl _ _))

theorem block_linked (hj : M.weight h j ∈ block (M.roots h) i) :
    linked (M.roots h) i j :=
  by_contra fun hn => M.weight_ne h j (inner_self_eq_zero.mp
    (block_orthogonal hn hj (M.in_block h (linked.refl _ _))))

theorem block_summand (i : M.Root F) : M.Summand (M.tangentBlock h i) :=
  M.side_summand h (M.block_partition h i)

theorem block_distinct (hn : ¬ linked (M.roots h) i j) :
    M.tangentBlock h j ≤ (M.tangentBlock h i)ᗮ :=
  M.side_disjoint h (M.block_partition h i) (fun _ hy _ hx => block_orthogonal hn hx hy)

variable (hi : isolated (M.roots h) i)
include hi

theorem solo (hx : x ∈ block (M.roots h) i) : ∃ t : ℝ, x = t • M.weight h i := by
  obtain ⟨t,ht⟩ := hi.block_mem hx
  refine ⟨t * π⁻¹,?_⟩
  rw [ht,mul_smul]
  rfl

theorem solo_side : M.tangentBlock h i =
    (ℝ ∙ (M.weight h i : T)) ⊔ M.joint i.val := by
  have hh := M.in_block h (linked.refl (M.roots h) i)
  refine le_antisymm (fun v hv => ?_) (sup_le ((span_singleton_le_iff_mem ..).mpr
    ((M.side_axis h).mpr hh)) (M.side_root h hh))
  refine M.side_induction h (M.block_partition h i)
    (P := fun v => v ∈ (ℝ ∙ (M.weight h i : T)) ⊔ M.joint i.val) ?_ ?_ ?_ hv
  · intro x hx
    obtain ⟨t,rfl⟩ := M.solo h hi hx
    exact Submodule.mem_sup_left (mem_span_singleton.mpr ⟨t,rfl⟩)
  · intro j hj y hy
    have he := (hi.only (M.block_linked h hj)).mp rfl
    subst j
    exact Submodule.mem_sup_right hy
  exact fun _ _ hx hy => Submodule.add_mem _ hx hy

end SymmetricPair
end
end PolarHeat
