/-
Diagonalization of a block by the stabilizer of its axis.
-/
import ClassicalGroups.PartRank

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions
open Geometric MatrixHeat

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}

variable {S T : Finset (Fin n)} {F : Family n} {x y : Vec n}

variable {b : Fin n} {X Y Z V W : Mat n} {U : unitary (Mat n)}


def pad (S : Finset (Fin n)) (v : Vec S.card) : Vec n :=
  fun i => if h : i ∈ S then v (label S ⟨i,h⟩) else 0

theorem pad_in (v : Vec S.card) (i : Fin S.card) : pad S v (slot S i) = v i := by
  rw [pad,dif_pos (slot_mem _ _),label_slot]

theorem pad_supported {v : Vec S.card} (h : ∑ a, v a = 0) : Supported S (pad S v) := by
  have he : ∀ i, i ∉ S → pad S v i = 0 := fun i hi => by simp [pad,hi]
  refine ⟨he,?_⟩
  simp only [slot_sum he,pad_in,h]

theorem pad_lay (v : Vec S.card) :
    generator (pad S v) = lay S (generator v) := by
  ext i j
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ S
    · rw [lay_in _ hi hj]
      by_cases he : i = j
      · subst j; simp [generator,pad,hi]
      have hl : label S ⟨i,hi⟩ ≠ label S ⟨j,hj⟩ :=
        (label S).injective.ne (Subtype.coe_ne_coe.mp he)
      simp [generator,he,hl]
    have he : i ≠ j := by rintro rfl;contradiction
    rw [lay_out _ (Or.inr hj)]
    simp [generator,he]
  rw [lay_out _ (Or.inl hi)]
  by_cases he : i=j
  · subst j; simp [generator,pad,hi]
  simp [generator,he]

def extendU (S : Finset (Fin n)) (u : unitary (Mat S.card)) : unitary (Mat n) := by
  refine ⟨lay S u.val + P Sᶜ,Matrix.mem_unitaryGroup_iff.mpr ?_⟩
  rw [star_add,lay_star,project_star,add_mul,mul_add,lay_mul,u.property.2,lay_one,
    lay_compl,add_zero,mul_add,compl_lay,project,zero_add,project_compl,add_sub_cancel]

theorem extendU_fix (S : Finset (Fin n)) (u : unitary (Mat S.card)) :
    ad (extendU S u) (P S) = P S := by
  symm
  rw [ad_iff]
  change _ * (lay S u.val + _) = (lay S u.val + _) * _
  rw [mul_add,add_mul,lay_left,lay_right,compl_mul_project,project_mul_compl]

theorem extendU_ad (S : Finset (Fin n)) (u : unitary (Mat S.card)) (A : Mat S.card) :
    ad (extendU S u) (lay S A) = lay S (ad u A) := by
  symm
  rw [ad_iff]
  change _ * (lay S u.val + _) = (lay S u.val + _) * _
  rw [mul_add,add_mul,lay_compl,compl_lay,lay_mul,lay_mul,from_ad]


theorem part_diagonal (h : X ∈ partSpace T) (ht : T = S ∨ T = Sᶜ) :
    ∃ x : Vec n, Supported T x ∧
      ∃ U : unitary (Mat n), ad U (axis S) = axis S ∧ X = ad U (gen x) := by
  obtain ⟨A,hA,rfl⟩ := h
  change Tangent A at hA
  obtain ⟨v,u,he⟩ := decompose hA.1
  have hv := hA.2
  rw [he,trace_conj,traceless] at hv
  have hx := pad_supported (S := T) hv
  refine ⟨pad T v,hx,extendU T u,ad_axis ?_,?_⟩
  · have hh := extendU_fix T u
    rcases ht with rfl|rfl
    · exact hh
    rw [project_compl,map_sub,ad_one] at hh
    exact sub_right_injective hh
  rw [gen,center_fix hx.sum,pad_lay,extendU_ad]
  exact congrArg _ he
end
end HeatKernel.FirstFoot.Branches
