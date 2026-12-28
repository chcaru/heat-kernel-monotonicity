/-
Weyl-invariant polynomial eigenfunctions in shifted angular variables.
They are normalized by their top coefficients, not by their dimensions.
-/
import ClassicalGroups.PoleDet

open Finset Real Filter
open scoped Topology

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Family

variable (G : Family)

variable {r : ℕ}

/-- Newton coefficients of a single mode. -/
def rowMode (k : ℕ) (x : Coord r) (j : Fin r) :=
  G.expand k fun l => G.scale l * basis x l j

def character (K : Fin r → ℕ) (x : Coord r) :=
  (Matrix.of fun i => G.rowMode (K i) x).det

def alternant (K : Fin r → ℕ) (x : Coord r) :=
  (Matrix.of fun i j => G.mode (K i) (x j)).det

theorem character_cont (K : Fin r → ℕ) : Continuous (G.character K) := by
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  simp only [Matrix.of_apply,rowMode,expand]
  exact continuous_finsetSum _ fun l _ =>
    continuous_const.mul (continuous_const.mul (basis_continuous (S := ℝ) l j))

theorem character_pole (K : Fin r → ℕ) : G.character K 1 = G.endpointDet K := by
  unfold character endpointDet
  congr 1
  ext i j
  simp [rowMode,endpoint,expand,bin,basis_one]

theorem rowMode_nodes (k : ℕ) (x : Coord r) (j : Fin r) :
    ∑ i, G.rowMode k x i * nodes x i j = G.mode k (x j) := by
  simp only [rowMode,expand,mode,q,Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [← interpolate x l j,mul_sum,mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem character_delta (K : Fin r → ℕ) (x : Coord r) :
    G.character K x * delta x = G.alternant K x := by
  rw [character,← det_nodes,← Matrix.det_mul,alternant]
  congr 1
  ext i j
  exact G.rowMode_nodes (K i) x j

theorem alternant_perm (K : Fin r → ℕ) (x : Coord r) (σ : Equiv.Perm (Fin r)) :
    G.alternant K (x ∘ σ) = (↑(Equiv.Perm.sign σ) : ℤ) * G.alternant K x :=
  Matrix.det_permute' σ (Matrix.of fun i j => G.mode (K i) (x j))

theorem character_perm (K : Fin r → ℕ) (x : Coord r) (σ : Equiv.Perm (Fin r)) :
    G.character K (x ∘ σ) = G.character K x := by
  refine extend_distinct (f := fun y => G.character K (y ∘ σ))
    ((G.character_cont K).comp (continuous_pi fun i => continuous_apply (σ i)))
    (G.character_cont K) ?_ x
  intro y hy
  apply mul_right_cancel₀ (Matrix.det_vandermonde_ne_zero_iff.mpr (hy.comp σ.injective))
  change G.character K (y ∘ σ) * delta (y ∘ σ) = G.character K y * delta (y ∘ σ)
  rw [character_delta,delta_perm,mul_left_comm,character_delta,alternant_perm]

theorem character_base (x : Coord r) : G.character (@Fin.val r) x = G.baseCoeff r := by
  rw [character, Matrix.det_of_lowerTriangular]
  · refine prod_congr rfl fun i _ => ?_
    simp only [Matrix.of_apply,rowMode,expand]
    rw [sum_eq_single i.val]
    · rw [basis_diag,mul_one]
    · intro k hk ne
      rw [basis_vanish x (lt_of_le_of_ne (Nat.le_of_lt_succ (mem_range.mp hk)) ne),
        mul_zero,mul_zero]
    · simp
  · intro i j hij
    change i < j at hij
    simp only [Matrix.of_apply,rowMode,expand]
    apply sum_eq_zero
    intro k hk
    ·
      simp [basis_vanish x ((Nat.le_of_lt_succ (mem_range.mp hk)).trans_lt
        (show i.val < j.val from hij))]

theorem powers_alternant (K : Fin r → ℕ) (x : Coord r) :
    (∏ i, G.scale (K i)) * (Matrix.of fun i j => x j ^ K i).det =
      ∑ L ∈ Fintype.piFinset (fun i => range (K i+1)),
        (∏ i, G.cutoff (K i) (L i)) * G.alternant L x := by
  rw [← Matrix.det_mul_column]
  unfold alternant
  have h := det_sum_expansion (fun i => G.cutoff (K i))
    (fun k j => G.mode k (x j)) (fun i => range (K i+1))
  simp only [G.expand_power,q] at h
  exact h
end Family
end
end HeatKernel.ClassicalGroups
