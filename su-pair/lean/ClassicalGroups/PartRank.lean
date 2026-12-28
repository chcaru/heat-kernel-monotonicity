/-
Real dimensions of the two traceless blocks, with or without the axis.
-/
import ClassicalGroups.ExtensionBlocks

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions
open Geometric MatrixHeat

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}

variable {S T : Finset (Fin n)} {F : Family n} {x y : Vec n}

variable {b : Fin n} {X Y Z V W : Mat n} {U : unitary (Mat n)}


open MetricHeat
open Module (finrank)

theorem dim_tangent (hn : 0 < n) : finrank ℝ (directions n) = n^2-1 := by
  obtain ⟨e,he,hs⟩ := real_basis (realCore n)
  suffices Axes (fun i => (e i).val) from this.dimension hn
  refine ⟨⟨fun i => (e i).property,?_⟩,he⟩
  intro X hX
  have h := congrArg (directions n).subtype (hs ⟨X,hX⟩)
  simp only [map_sum,map_smul] at h
  exact h

theorem dim_part (hs : 0 < S.card) : finrank ℝ (partSpace S) = S.card^2-1 :=
  ((Submodule.equivMapOfInjective (lay S) (lay_injective S) (directions _)).finrank_eq.symm).trans
    (dim_tangent hs)

def enlarged (S T : Finset (Fin n)) := partSpace T ⊔ Submodule.span ℝ {axis S}

theorem separated_axis (hs : Small S) (ht : T = S ∨ T = Sᶜ) :
    axis S ∉ partSpace T := by
  intro h
  obtain ⟨i,j,hc⟩ := hs.cut
  have he : (P S * axis S * P S).trace = 0 := by
    rcases ht with rfl|rfl
    · rw [(part_iff.mp h).2,(part_iff.mp h).1.2]
    rw [other_corner' h,Matrix.trace_zero]
  rw [axis_trace S (Fin.pos i)] at he
  exact mul_ne_zero nonzero_period (Complex.ofReal_ne_zero.mpr (q_pos hc).ne') he

theorem add_rank {A B : Submodule ℝ (Mat n)} (hd : Disjoint A B) :
    finrank ℝ (A ⊔ B : Submodule ℝ (Mat n)) = finrank ℝ A + finrank ℝ B := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [show A ⊓ B = ⊥ from hd.eq_bot,finrank_bot,add_zero] at h
  exact h

theorem Small.compl_pos (hs : Small S) : 0 < Sᶜ.card := by
  obtain ⟨_,j,h⟩ := hs.cut
  exact card_pos.mpr ⟨j,mem_compl.mpr h.hj⟩

theorem dim_enlarged (hs : Small S) (ht : T = S ∨ T = Sᶜ) :
    finrank ℝ (enlarged S T) = T.card^2 := by
  have hp : 0 < T.card := by rcases ht with rfl|rfl;exact hs.1;exact hs.compl_pos
  rw [enlarged,add_rank (Submodule.disjoint_span_singleton.mpr
    fun h => False.elim (separated_axis hs ht h)),dim_part hp,finrank_span_singleton (axis_ne hs)]
  exact Nat.sub_add_cancel (show 0 < T.card^2 by positivity)

theorem in_enlarged (h : X ∈ enlarged S T) :
    ∃ A ∈ partSpace T, ∃ a : ℝ, X = A + a • axis S := by
  obtain ⟨A,hA,B,hB,rfl⟩ := Submodule.mem_sup.mp h
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hB
  exact ⟨A,hA,a,rfl⟩
end
end HeatKernel.FirstFoot.Branches
