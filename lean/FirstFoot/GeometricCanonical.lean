/-
An explicit Parseval frame, with the n projected diagonals and
the two normalized rotations of each pair. The unused slots of
the finite index type are filled by zero.
-/
import FirstFoot.GeometricBalanced
import FirstFoot.GeometricContraction

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Geometric
noncomputable section

open Turns Weyl Torus
open Wronskians
open Complex (I)
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {t : ℝ} {u : Vec n}

open Matrix

abbrev Directions (n : ℕ) := Fin n ⊕ ((Fin n × Fin n) × Bool)

def normalizedPair (i j : Fin n) (c : ℂ) : Mat n :=
  if i < j then (√2)⁻¹ • rotation i j c else 0

def canonical (n : ℕ) : Directions n → Mat n
  | .inl i => generator (balanced i)
  | .inr ((i,j),s) => normalizedPair i j (if s then 1 else I)

theorem tangent_canonical (n : ℕ) (k : Directions n) : Tangent (canonical n k) := by
  rcases k with i|⟨⟨i,j⟩,s⟩
  · exact tangent_balanced i
  rw [canonical,normalizedPair]
  split
  · next hi =>
    obtain ⟨hs,ht⟩ := tangent_rotate hi.ne (if s then 1 else I)
    exact ⟨by rw [star_smul,star_trivial,hs,smul_neg],by rw [trace_smul,ht,smul_zero]⟩
  exact ⟨by simp,by simp⟩

theorem pairing_smul (X Y : Mat n) (r : ℝ) : pairing X (r • Y) = r * pairing Y X := by
  rw [pairing_symm,pairing,smul_mul_assoc,trace_smul,← smul_neg,Complex.smul_re,smul_eq_mul]
  rfl

theorem normalized_eq (X : Mat n) (i j : Fin n) (c : ℂ) :
    pairing X (normalizedPair i j c) • normalizedPair i j c =
      if i < j then (1/2:ℝ) • (pairing (rotation i j c) X • rotation i j c) else 0 := by
  unfold normalizedPair
  split
  · rw [pairing_smul,smul_smul,smul_smul,mul_right_comm,← mul_inv,
      Real.mul_self_sqrt (by norm_num),one_div]
  rw [smul_zero]

theorem normalized_sum (X : Mat n) :
    (∑ i : (Fin n × Fin n) × Bool,
      pairing X (canonical n (.inr i)) • canonical n (.inr i)) =
      (∑ i, ∑ j ∈ Ioi i, piece X i j) := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,canonical,↓reduceIte,normalized_eq,
    Bool.false_eq_true]
  refine sum_congr rfl fun i _ => ?_
  rw [show Ioi i = univ.filter (i < ·) by ext; simp,sum_filter]
  refine sum_congr rfl fun j _ => ?_
  split <;> simp [piece,smul_add]

theorem canonical_frame (b : Fin n) : Frame (canonical n) := by
  refine ⟨tangent_canonical n,?_⟩
  intro X h
  rw [Fintype.sum_sum_type,normalized_sum]
  simp only [canonical,h.sum_balanced b]
  exact h.reconstruct

end
end HeatKernel.FirstFoot.Geometric
