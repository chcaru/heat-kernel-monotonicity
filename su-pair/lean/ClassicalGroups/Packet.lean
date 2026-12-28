/-
A partial spectral resolution with at most one real axis of each sign.
A zero vector means that its axis is absent.
-/
import ClassicalGroups.Extension

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open scoped Classical
variable {T : Anti E} {U : Motion E}

def countAxis (x : E) := if x = 0 then 0 else 1

omit [InnerProductSpace ℂ E] in
theorem axis_bound (x : E) : countAxis x ≤ 1 := by unfold countAxis; split <;> simp

theorem axis_orth {x : E} (h : x = 0 ∨ ‖x‖ = 1) :
    Orthonormal ℂ (fun _ : Fin (countAxis x) => x) := by
  rcases h with h|h
  · simp [h,countAxis,orthonormal_iff_ite]
  · have hn : x ≠ 0 := fun hx => by simp [hx] at h
    rw [show countAxis x = 1 by simp [countAxis,hn]]
    exact orthonormal_iff_ite.mpr fun i j => by rw [if_pos (Subsingleton.elim i j),inner_of_unit h]

structure Packet (T : Anti E) (U : Motion E) where
  list : Pairs T U
  p : E
  n : E
  p_axis : p = 0 ∨ ‖p‖ = 1
  n_axis : n = 0 ∨ ‖n‖ = 1
  p_free : list.Free p
  n_free : list.Free n
  p_real : T p = p
  n_real : T n = n
  adj : ⟪p,n⟫_ℂ = 0
  p_action : U p = p
  n_action : U n = -n

namespace Packet

def empty (T : Anti E) (U : Motion E) : Packet T U where
  list := Pairs.nil T U
  p := 0
  n := 0
  p_axis := Or.inl rfl
  n_axis := Or.inl rfl
  p_free := Pairs.free_zero _
  n_free := Pairs.free_zero _
  p_real := T.zero
  n_real := T.zero
  adj := by simp
  p_action := map_zero _
  n_action := by simp

variable (A : Packet T U)

abbrev Index := (Fin A.list.r ⊕ Fin A.list.r) ⊕ (Fin (countAxis A.p) ⊕ Fin (countAxis A.n))

def cols : A.Index → E :=
  Sum.elim A.list.columns (Sum.elim (fun _ => A.p) (fun _ => A.n))

def phases : A.Index → ℂ := Sum.elim A.list.roots (Sum.elim (fun _ => 1) (fun _ => -1))

theorem orth : Orthonormal ℂ A.cols := by
  refine ortho_sum A.list.columns_orth (ortho_sum (axis_orth A.p_axis)
    (axis_orth A.n_axis) (fun _ _ => A.adj)) ?_
  rintro i (j|j)
  · exact inner_eq_zero_symm.mp (A.list.columns_free A.p_free i)
  · exact inner_eq_zero_symm.mp (A.list.columns_free A.n_free i)

theorem eigen (h : Respects T U) (i : A.Index) : U (A.cols i) = A.phases i • A.cols i := by
  rcases i with i|(i|i)
  · exact A.list.columns_eigen h i
  · exact A.p_action.trans (one_smul ℂ _).symm
  · exact A.n_action.trans (neg_one_smul ℂ _).symm

def size := 2 * A.list.r + countAxis A.p + countAxis A.n

theorem size_eq : A.size = Fintype.card A.Index := by
  simp [size,Index]; omega

theorem bound [FiniteDimensional ℂ E] : A.size ≤ Module.finrank ℂ E :=
  A.size_eq.trans_le A.orth.linearIndependent.fintype_card_le_finrank

def space := (Submodule.span ℂ (Set.range A.cols))ᗮ

theorem space_iff (x : E) : x ∈ A.space ↔ ∀ i, ⟪x,A.cols i⟫_ℂ = 0 := by
  rw [space, Submodule.mem_orthogonal']
  refine ⟨fun h i => h _ (Submodule.subset_span (Set.mem_range_self _)),?_⟩
  intro h y hy
  induction hy using Submodule.span_induction with
  | mem y hy => obtain ⟨i,rfl⟩ := hy; exact h i
  | zero => simp
  | add x y _ _ a b => rw [inner_add_right,a,b,zero_add]
  | smul c x _ a => rw [inner_smul_right,a,mul_zero]

theorem free_iff (x : E) : x ∈ A.space ↔
    A.list.Free x ∧ ⟪x,A.p⟫_ℂ = 0 ∧ ⟪x,A.n⟫_ℂ = 0 := by
  rw [A.space_iff]
  constructor
  · intro hh
    refine ⟨fun i => ⟨hh (.inl (.inl i)),hh (.inl (.inr i))⟩,?_,?_⟩
    · by_cases hp : A.p = 0
      · simp [hp]
      exact hh (.inr (.inl ⟨0,by simp [countAxis,hp]⟩))
    · by_cases hn : A.n = 0
      · simp [hn]
      exact hh (.inr (.inr ⟨0,by simp [countAxis,hn]⟩))
  · rintro ⟨h,hp,hn⟩ i
    rcases i with i|(i|i)
    · exact A.list.columns_free h i
    · exact hp
    · exact hn

end Packet
end Polar
end
end HeatKernel.ClassicalGroups
