/-
Finite Jacobi heat evolution of a monomial. The jets are computed
in the scaled monomial basis, so time derivatives use a bidiagonal
operator on coefficients.
-/
import ClassicalGroups.Jacobi

open Finset Real Filter
open scoped Topology

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Family

variable (G : Family)

/-- A single Fourier term, in derivative order i and power k. -/
def term (i k j : ℕ) (t : ℝ) :=
  (-G.rate j)^i * G.coeff j k * exp (-G.rate j * t)

/-- Spectral cutoff with finite initial data qₘ. -/
def jet (m i k : ℕ) (t : ℝ) :=
  ∑ j ∈ range (m+1), G.cutoff m j * G.term i k j t

variable {m k i : ℕ}

theorem jet_vanish (h : m < k) (i : ℕ) (t : ℝ) : G.jet m i k t = 0 := by
  refine sum_eq_zero fun j hj => ?_
  simp [term, G.coeff_vanish ((Nat.le_of_lt_succ (mem_range.mp hj)).trans_lt h)]

theorem jet_zero (m k : ℕ) : G.jet m 0 k 0 = if m = k then 1 else 0 := by
  simpa [jet,term] using G.inverse_formula m k

theorem jet_next (m i k : ℕ) (t : ℝ) :
    G.jet m (i+1) k t = G.rate (k+1) * G.jet m i (k+1) t - G.rate k * G.jet m i k t := by
  rw [jet,jet,jet,mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [term,pow_succ]
  linear_combination (G.cutoff m j * (-G.rate j)^i * exp (-G.rate j * t)) * G.coeff_rate j k

theorem jet_time (m i k : ℕ) (t : ℝ) :
    HasDerivAt (G.jet m i k) (G.jet m (i+1) k t) t := by
  unfold jet
  apply HasDerivAt.fun_sum
  intro j _
  have h := (((hasDerivAt_id' t).const_mul (-G.rate j)).exp.const_mul
    ((-G.rate j)^i * G.coeff j k)).const_mul (G.cutoff m j)
  exact h.congr_deriv (by simp only [term,pow_succ]; ring)

theorem jet_below (h : k+i < m) : G.jet m i k 0 = 0 := by
  induction i generalizing k with
  | zero => simp [jet_zero,show m ≠ k by omega]
  | succ i ih => rw [jet_next,ih (by omega),ih (by omega)]; ring

theorem jet_diag (h : k+i ≤ m) : 0 ≤ G.jet m i k 0 := by
  induction i generalizing k with
  | zero => rw [jet_zero]; split <;> norm_num
  | succ i ih =>
    rw [jet_next,G.jet_below (show k+i < m by omega),mul_zero,sub_zero]
    exact mul_nonneg (G.rate_nn _) (ih (by omega))

variable {r : ℕ}

/-- Row k is the vector of jets of the k-th coefficient in descending order. -/
def row (r m : ℕ) (t : ℝ) (k : ℕ) (i : Fin r) := G.jet m i.rev k t

def cutMinor (m : ℕ) (K : Fin r → ℕ) (t : ℝ) :=
  (Matrix.of (G.row r m t ∘ K)).det

theorem increasing_gap {K : Fin r → ℕ} (hk : StrictMono K) (i j : Fin r) (h : i ≤ j) :
    K i + j.val ≤ K j + i.val := by
  cases r with
  | zero => exact i.elim0
  | succ n =>
    induction j using Fin.induction with
    | zero => rw [le_antisymm h (Fin.zero_le _)]
    | succ j ih =>
      rcases h.eq_or_lt with rfl|hlt
      · exact le_rfl
      have h₀ := ih (by simp only [Fin.le_def, Fin.val_castSucc]; simp only [Fin.lt_def,Fin.val_succ] at hlt; omega)
      have hstep := hk (show j.castSucc < j.succ from Fin.castSucc_lt_succ)
      simp only [Fin.val_succ,Fin.val_castSucc] at *
      omega

variable {K : Fin r → ℕ}

theorem zero_row (i : Fin r) (h : m < K i) (t : ℝ) : G.cutMinor m K t = 0 := by
  exact Matrix.det_eq_zero_of_row_eq_zero i fun _ => G.jet_vanish h _ _

theorem degree_bound (hk : StrictMono K) (hm : ∀ i, K i ≤ m) (i : Fin r) :
    K i + i.rev.val ≤ m := by
  have hi := i.isLt
  let j : Fin r := ⟨r-1,by omega⟩
  have hj : j.val = r-1 := rfl
  have h := increasing_gap hk i j (by omega)
  have := hm j
  rw [Fin.val_rev]
  omega

theorem start_nn (hk : StrictMono K) (m : ℕ) : 0 ≤ G.cutMinor m K 0 := by
  by_cases hm : ∀ i, K i ≤ m
  case neg =>
    push Not at hm
    obtain ⟨i,hi⟩ := hm
    exact (G.zero_row i hi 0).ge
  have hl : (Matrix.of (G.row r m 0 ∘ K)).BlockTriangular OrderDual.toDual := by
    intro i j h
    change i < j at h
    apply G.jet_below
    have hd := degree_bound hk hm i
    rw [Fin.val_rev] at hd
    change K i + j.rev.val < m
    rw [Fin.val_rev]
    omega
  rw [cutMinor,Matrix.det_of_lowerTriangular _ hl]
  exact prod_nonneg fun i _ => G.jet_diag (degree_bound hk hm i)
end Family
end
end HeatKernel.ClassicalGroups
