/-
Uniform summability in the Taylor index, including orders beyond the rank.
-/
import ClassicalGroups.RemoveOrder

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.EdgeJets
noncomputable section

open Wronskians Gaussian Lattice ShortTime

variable {m n : ℕ} {T t D : ℝ}

theorem free_B {q r : ℕ} {k : ℤ} (hk : k ≠ 0) (ht : 0 < T) (hz : ‖z‖ ≤ 2*T) :
    ‖B q r (k:ℂ) z‖ ≤ exp ((2*r+T/16)*(k:ℝ)^2+7*q) := by
  have h1 := int_one hk
  let h := (2*r+T/16)*(k:ℝ)^2+6*q
  refine le_trans (norm_sum_le _ _) (le_trans (sum_le_card_nsmul _ _ (exp h) ?_) ?_)
  · intro l _
    rw [norm_div,norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_natCast,norm_pow,
      mul_div_assoc]
    have ha : ‖(k:ℂ)‖^(r-l) ≤ exp ((r:ℝ)*(k:ℝ)^2) := by
      refine (pow_le_pow_left₀ (norm_nonneg (k:ℂ))
        ((norm_square k).trans (le_trans (by linarith) (add_one_le_exp ((k:ℝ)^2)))) _).trans ?_
      rw [← exp_nat_mul]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le r l)
        (by positivity))
    refine (mul_le_mul (mul_le_mul (choose_bound r l) ha (by positivity) (by positivity))
      (power_linear ht hz (q-l)) (by positivity) (by positivity)).trans ?_
    rw [← exp_add,← exp_add]
    apply exp_le_exp.mpr
    have hq : ((q-l:ℕ):ℝ) ≤ q := by exact_mod_cast Nat.sub_le q l
    unfold h
    nlinarith
  rw [card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  refine (mul_le_mul_of_nonneg_right (add_one_le_exp q) (exp_pos h).le).trans ?_
  rw [← exp_add]
  apply exp_le_exp.mpr
  unfold h
  nlinarith

theorem free_col {q : ℕ} {k : ℤ} (ht : 0 < T)
    (hn : 1024*n ≤ T) :
    ∑ i : Fin n, ‖B q (consecutive n i) (k:ℂ) (T:ℂ)‖ ≤
      exp (T/8*(k:ℝ)^2) * (exp 7)^q := by
  by_cases hk : k = 0
  · simp only [hk,Int.cast_zero,B_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,exp_zero,one_mul]
    by_cases h : ∃ i : Fin n, consecutive n i = q
    · obtain ⟨j,rfl⟩ := h
      simp [index_inj.eq_iff,apply_ite]
      exact one_le_pow₀ (one_le_exp (by norm_num))
    push Not at h
    simp [h]
    positivity
  have hh := int_one hk
  have hz : ‖(T:ℂ)‖ ≤ 2*T := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht];linarith
  refine le_trans (sum_le_card_nsmul _ _ (exp ((2*n+T/16)*(k:ℝ)^2+7*q)) ?_) ?_
  · intro i _
    refine (free_B hk ht hz).trans (exp_le_exp.mpr (add_le_add_left ?_ _))
    have hi : (consecutive n i:ℝ) ≤ n := by exact_mod_cast (index_lt i).le
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  rw [card_univ,Fintype.card_fin,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (le_trans (by linarith)
    (add_one_le_exp n)) (exp_pos _).le).trans ?_
  rw [← exp_nat_mul,← exp_add,← exp_add,exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_right hn (sq_nonneg (k:ℝ))]


def cx (v : Fin (m+1) → ℤ) (q : ℕ) (T : ℝ) :=
  Matrix.of fun i j => B (if j = 0 then q else index m j)
    (consecutive (m+1) i) (v j:ℂ) (T:ℂ)

theorem jet_norm (v : Fin (m+1) → ℤ) (q : ℕ) (T : ℝ) :
    |(jet v q T).det| ≤ ∏ j, ∑ i, ‖cx v q T i j‖ := by
  have he : ((jet v q T).det:ℂ) = (cx v q T).det := by
    refine (RingHom.map_det Complex.ofRealHom (jet v q T)).trans ?_
    congr 1
    ext i j : 1
    simp [jet,cx,B]
  rw [← Real.norm_eq_abs,← Complex.norm_real,he]
  exact det_bound _

theorem width_index (j : Fin (m+1)) : index m j ≤ m := by
  cases j using Fin.cases with
  | zero => simp [index]
  | succ i => simpa [index] using (index_lt i).le

theorem jet_free (v : Fin (m+1) → ℤ) (q : ℕ) (w : Window (m+1) T) :
    |(jet v q T).det| ≤ exp (T/8*cost v) * (exp 7)^q := by
  rw [ShortTime.cost,mul_sum,exp_sum,Fin.prod_univ_succ,mul_right_comm]
  refine (jet_norm v q T).trans ?_
  rw [Fin.prod_univ_succ]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · simp only [cx,Matrix.of_apply,if_true]
    exact free_col w.pos w.rank
  apply prod_le_prod (fun _ _ => by positivity)
  intro i _
  simp only [cx,Matrix.of_apply,Fin.succ_ne_zero,if_false]
  exact col_bound (by have := width_index i.succ; omega) w.pos w.rank
    (by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos w.pos];linarith [w.pos])

theorem jet_tight (v : Fin (m+1) → ℤ) (w : Window (m+1) T) (hq : n ≤ 2*(m+1)) :
    |(jet v n T).det| ≤ exp (T/8*cost v) := by
  rw [ShortTime.cost,mul_sum,exp_sum]
  apply (jet_norm v n T).trans
  apply prod_le_prod (fun _ _ => by positivity)
  intro i _
  exact col_bound (by split;exact hq;have := width_index i;omega) w.pos w.rank
    (by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos w.pos];linarith [w.pos])
end
end HeatKernel.FirstFoot.EdgeJets
