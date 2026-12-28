/-
Jacobi eigenmodes and their exact projections. The value at the pole
is obtained as a limit of the scaled-monomial moments.
-/
import ClassicalGroups.Symmetry

open Finset Real Filter
open scoped Topology

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Family

variable (G : Family)

def expand (j : ℕ) (v : ℕ → ℝ) := ∑ k ∈ range (j+1), G.coeff j k * v k

def mode (j : ℕ) (x : ℝ) := G.expand j fun k => G.q k x

@[fun_prop] theorem q_cont (k : ℕ) : Continuous (G.q k) := by unfold q; fun_prop

@[fun_prop] theorem mode_cont (j : ℕ) : Continuous (G.mode j) := by unfold mode expand; fun_prop

theorem expand_eigen (j : ℕ) (v : ℕ → ℝ) :
    G.expand j (fun k => G.rate k * (v (k-1) - v k)) = -G.rate j * G.expand j v := by
  let f := fun k => G.rate k * G.coeff j k * v (k-1)
  have hes : ∑ k ∈ range (j+1), f (k+1) = ∑ k ∈ range (j+1), f k := by
    have h₁ := sum_range_succ' f (j+1)
    have h₂ := sum_range_succ f (j+1)
    rw [show f 0 = 0 by simp [f],add_zero] at h₁
    rw [show f (j+1) = 0 by simp [f,G.coeff_vanish (Nat.lt_succ_self _)],add_zero] at h₂
    exact h₁.symm.trans h₂
  unfold expand
  rw [← sub_eq_zero, mul_sum, ← sum_sub_distrib]
  calc
    _ = ∑ k ∈ range (j+1), (f k - f (k+1)) := by
      refine sum_congr rfl fun k hk => ?_
      unfold f
      rw [← coeff_rate,Nat.add_sub_cancel]
      ring
    _ = 0 := by rw [sum_sub_distrib, hes, sub_self]

def projection (m j : ℕ) := G.expand j (G.gram m)

theorem projection_rate (m j : ℕ) :
    G.rate (m+1) * G.projection m j =
    (G.rate (m+1) - G.rate j) * G.projection (m+1) j := by
  have h := G.expand_eigen j (G.gram (m+1))
  rw [sub_mul,sub_eq_add_neg,← neg_mul,projection,projection,← h]
  unfold expand
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  have he := G.balance (m+1) k
  rw [Nat.add_sub_cancel] at he
  linear_combination G.coeff j k * he

theorem projection_limit (j : ℕ) :
    Tendsto (fun m => G.projection m j) atTop (𝓝 (G.mode j 1)) := by
  unfold projection mode expand
  apply tendsto_finsetSum
  intro k _
  simpa [q] using (G.gram_limit k).const_mul (G.coeff j k)


theorem projection_transport {m n : ℕ} (h : m ≤ n) (j : ℕ) :
    G.projection m j * G.cutoff n j = G.cutoff m j * G.projection n j := by
  induction h using Nat.decreasingInduction with
  | self => exact mul_comm ..
  | of_succ i h ih =>
    apply mul_left_cancel₀ (G.rate_pos (Nat.succ_pos i)).ne'
    rw [← mul_assoc,projection_rate,← mul_assoc _ (G.cutoff i j),cutoff_rate,
      mul_assoc,ih,mul_assoc]

theorem projection_eq (m j : ℕ) : G.projection m j = G.cutoff m j * G.mode j 1 := by
  have h := (G.cutoff_limit j).const_mul (G.projection m j)
  rw [mul_one] at h
  apply tendsto_nhds_unique_of_eventuallyEq h ((G.projection_limit j).const_mul _)
  filter_upwards [eventually_ge_atTop m] with n hn
  exact G.projection_transport hn j

theorem mode_mean (m j : ℕ) :
    G.mean (fun x => G.q m x * G.mode j x) = G.cutoff m j * G.mode j 1 := by
  rw [← projection_eq]
  have e : (fun x => G.q m x * G.mode j x) = fun x =>
      ∑ k ∈ range (j+1), G.coeff j k * (G.q m x * G.q k x) := by
    funext x
    simp only [mode,expand,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..
  rw [e,G.mean_sum _ (fun k x => G.coeff j k * (G.q m x * G.q k x)) (by intros; fun_prop)]
  simp only [mean_smul,projection,expand,gram]


theorem orthogonality (i j : ℕ) :
    G.mean (fun x => G.mode i x * G.mode j x) = if i = j then G.mode j 1 else 0 := by
  have h (a b : ℕ) (h : a ≤ b) : G.mean (fun x => G.mode a x * G.mode b x) =
      if a = b then G.mode b 1 else 0 := by
    have e : (fun x => G.mode a x * G.mode b x) = fun x =>
        ∑ k ∈ range (a+1), G.coeff a k * (G.q k x * G.mode b x) := by
      funext x
      rw [mode,expand,Finset.sum_mul]
      exact sum_congr rfl fun _ _ => mul_assoc ..
    rw [e,G.mean_sum _ (fun k x => G.coeff a k * (G.q k x * G.mode b x)) (by intros; fun_prop)]
    simp only [mean_smul,mode_mean]
    rw [sum_eq_single a, coeff_diag]
    · rcases h.eq_or_lt with rfl|hlt
      · rw [← mul_assoc,inv_mul_cancel₀ (G.cutoff_pos le_rfl).ne',one_mul,if_pos rfl]
      simp [G.cutoff_vanish hlt,hlt.ne]
    · intro k hk ne
      have := mem_range.mp hk
      rw [G.cutoff_vanish (by omega : k < b),zero_mul,mul_zero]
    · simp
  rcases le_or_gt i j with hij|hij
  · exact h i j hij
  rw [show (fun x => G.mode i x * G.mode j x) = fun x => G.mode j x * G.mode i x
    from funext fun _ => mul_comm ..,h j i hij.le,if_neg hij.ne,if_neg hij.ne']


theorem expand_range {j m : ℕ} (h : j ≤ m) (v : ℕ → ℝ) :
    G.expand j v = ∑ k ∈ range (m+1), G.coeff j k * v k := by
  refine sum_subset (range_mono (Nat.succ_le_succ h)) ?_
  intro k _ hk
  have : j < k := by simp at hk; omega
  simp [G.coeff_vanish this]

theorem expand_inverse (m : ℕ) (v : ℕ → ℝ) :
    ∑ j ∈ range (m+1), G.cutoff m j * G.expand j v = v m := by
  calc
    _ = ∑ j ∈ range (m+1), ∑ k ∈ range (m+1), G.cutoff m j * G.coeff j k * v k := by
      refine sum_congr rfl fun j hj => ?_
      rw [G.expand_range (Nat.le_of_lt_succ (mem_range.mp hj)),mul_sum]
      exact sum_congr rfl fun k _ => (mul_assoc ..).symm
    _ = _ := by
      rw [sum_comm]
      simp_rw [← Finset.sum_mul,G.inverse_formula]
      simp

theorem expand_power (m : ℕ) (x : ℝ) :
    ∑ j ∈ range (m+1), G.cutoff m j * G.mode j x = G.q m x :=
  G.expand_inverse m (fun k => G.q k x)
end Family
end
end HeatKernel.ClassicalGroups
