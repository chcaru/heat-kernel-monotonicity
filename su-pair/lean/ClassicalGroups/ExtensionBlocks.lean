/-
The corner embedding is multiplicative and preserves adjoints, traces and tangency.
-/
import ClassicalGroups.Compress

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions
open Geometric MatrixHeat

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}

variable {S T : Finset (Fin n)} {F : Family n} {x y : Vec n}

variable {b : Fin n} {X Y Z V W : Mat n} {U : unitary (Mat n)}


variable (A B : Mat S.card)

theorem lay_star : star (lay S A) = lay S (star A) := by
  ext i j
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ S
    · rw [Matrix.star_apply,lay_in _ hi hj,lay_in _ hj hi,Matrix.star_apply]
    rw [Matrix.star_apply,lay_out _ (Or.inr hj),lay_out _ (Or.inl hj),star_zero]
  rw [Matrix.star_apply,lay_out _ (Or.inl hi),lay_out _ (Or.inr hi),star_zero]

theorem lay_one (S : Finset (Fin n)) : lay S 1 = P S := by
  ext i j
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ S
    · rw [lay_in _ hi hj,Matrix.one_apply,P,Matrix.diagonal_apply]
      simp [hi]
    have he : i ≠ j := by rintro rfl; contradiction
    rw [lay_out _ (Or.inr hj),P,Matrix.diagonal_apply_ne _ he]
  by_cases he : i = j
  · subst j;rw [lay_out _ (Or.inl hi)]; simp [P,hi]
  rw [lay_out _ (Or.inl hi),P,Matrix.diagonal_apply_ne _ he]

theorem lay_trace : (lay S A).trace = A.trace := by
  simp only [Matrix.trace,Matrix.diag_apply]
  rw [slot_sum (S := S) (fun i hi => lay_out _ (Or.inl hi))]
  simp only [lay_slot]

theorem lay_mul : lay S A * lay S B = lay S (A * B) := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ S
    · rw [lay_in _ hi hj,Matrix.mul_apply,slot_sum (S := S)
        (fun k hk => by rw [lay_out A (Or.inr hk),zero_mul])]
      apply sum_congr rfl
      intro k _
      rw [lay_in _ hi (slot_mem _ _),lay_in _ (slot_mem _ _) hj,label_slot]
    rw [lay_out _ (Or.inr hj)]
    exact sum_eq_zero fun k _ => by rw [lay_out B (Or.inr hj),mul_zero]
  rw [lay_out _ (Or.inl hi)]
  exact sum_eq_zero fun k _ => by rw [lay_out A (Or.inl hi),zero_mul]

theorem lay_tangent : Tangent (lay S A) ↔ Tangent A := by
  rw [Tangent,Tangent,lay_star,← map_neg,(lay_injective S).eq_iff,lay_trace]


theorem lay_right : lay S A * P S = lay S A := by rw [← lay_one,lay_mul,mul_one]

theorem lay_left : P S * lay S A = lay S A := by rw [← lay_one,lay_mul,one_mul]

theorem lay_compl : lay S A * P Sᶜ = 0 := by
  rw [project_compl,mul_sub,mul_one,lay_right,sub_self]

theorem compl_lay : P Sᶜ * lay S A = 0 := by
  rw [project_compl,sub_mul,one_mul,lay_left,sub_self]

def partSpace (S : Finset (Fin n)) := (MetricHeat.directions S.card).map (lay S)

theorem part_iff : X ∈ partSpace S ↔ Tangent X ∧ P S * X * P S = X := by
  constructor
  · rintro ⟨Y,hy,rfl⟩
    exact ⟨(lay_tangent _).mpr hy,by rw [lay_left,lay_right]⟩
  rintro ⟨ht,he⟩
  refine ⟨corner S X,(lay_tangent _).mp ?_,(lay_corner _ _).trans he⟩
  rwa [lay_corner,he]

theorem other_corner (h : X ∈ partSpace S) : P Sᶜ * X * P Sᶜ = 0 := by
  obtain ⟨A,_,rfl⟩ := h
  rw [compl_lay,zero_mul]

theorem other_corner' (h : X ∈ partSpace Sᶜ) : P S * X * P S = 0 := by
  simpa only [compl_compl] using other_corner h
end
end HeatKernel.FirstFoot.Branches
