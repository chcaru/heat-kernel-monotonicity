/-
Weighted one-dimensional Laplacian in the physical angle. The formulas
extend across the endpoints and implement the ∂t = Δ convention.
-/
import ClassicalGroups.Scalar

open Finset Real Filter
open scoped Topology

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Family

variable (G : Family)

def orb (k : ℕ) (u : ℝ) := G.q k (point u)

def osc (j : ℕ) (u : ℝ) := G.mode j (point u)

def grad (k : ℕ) (u : ℝ) :=
  G.scale k * (k * point u ^ (k-1) * (-sin u/2))

theorem orb_deriv (k : ℕ) (u : ℝ) : HasDerivAt (G.orb k) (G.grad k u) u :=
  ((point_deriv u).pow k).const_mul _

theorem orb_gen (k : ℕ) (u : ℝ) :
    HasDerivAt (fun y => G.weight y * G.grad k y)
      (G.weight u * (G.rate k * (G.orb (k-1) u - G.orb k u))) u := by
  cases k with
  | zero => simpa [grad] using hasDerivAt_const u (0:ℝ)
  | succ k =>
    have he : (fun y => G.weight y * G.grad (k+1) y) =
        fun y => (G.scale (k+1) * (k+1:ℝ)) * (G.flux y * point y ^ k) := by
      funext y
      simp only [grad,flux,Nat.succ_sub_one,Nat.cast_succ]
      ring
    rw [he]
    apply ((G.flux_power k u).const_mul _).congr_deriv
    simp only [orb,q,Nat.succ_sub_one,rate,scale_step,Nat.cast_succ]
    have := G.alpha_pos
    field_simp
    ring

def gradMode (j : ℕ) (u : ℝ) := G.expand j (fun k => G.grad k u)

theorem osc_deriv (j : ℕ) (u : ℝ) : HasDerivAt (G.osc j) (G.gradMode j u) u :=
  HasDerivAt.fun_sum (A := fun k x => G.coeff j k * G.orb k x)
    (u := range (j+1)) fun k _ => (G.orb_deriv k u).const_mul _

theorem osc_gen (j : ℕ) (u : ℝ) :
    HasDerivAt (fun y => G.weight y * G.gradMode j y)
      (G.weight u * (-G.rate j * G.osc j u)) u := by
  have he : (fun y => G.weight y * G.gradMode j y) =
      fun y => ∑ k ∈ range (j+1), G.coeff j k * (G.weight y * G.grad k y) := by
    funext y
    simp only [gradMode,expand,mul_sum]
    exact sum_congr rfl fun k _ => mul_left_comm ..
  rw [he]
  apply (HasDerivAt.fun_sum (A := fun k y => G.coeff j k * (G.weight y * G.grad k y))
    (u := range (j+1)) fun k _ => (G.orb_gen k u).const_mul _).congr_deriv
  change _ = G.weight u * (-G.rate j * G.expand j (fun k => G.orb k u))
  rw [← expand_eigen, expand, mul_sum]
  exact sum_congr rfl fun k _ => mul_left_comm ..

theorem grad_bound (k : ℕ) (u : ℝ) : ‖G.grad k u‖ ≤ 12^k := by
  have h : (k:ℝ) ≤ 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  have hp := pow_le_one₀ (point_mem u).1 (point_mem u).2 (n := k-1)
  have hs : |-sin u/2| ≤ 1 := by rw [abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith [abs_sin_le_one u]
  rw [grad,Real.norm_eq_abs,abs_mul, abs_of_pos (G.scale_pos _), abs_mul,
    abs_of_nonneg (by have := (point_mem u).1; positivity : 0 ≤ (k:ℝ)*point u^(k-1))]
  calc
    _ ≤ 6^k * (2^k * (1:ℝ) * 1) := by
      have := (point_mem u).1
      gcongr
      exact G.scale_bound k
    _ = _ := by rw [mul_one,mul_one,← mul_pow]; norm_num

theorem weight_le (u : ℝ) : ‖G.weight u‖ ≤ 2 := by
  rw [Real.norm_of_nonneg (G.weight_nn u)]
  cases G <;> simp only [weight]
  · norm_num
  · linarith [neg_one_le_cos u]
  nlinarith [sin_sq_le_one u]
end Family
end
end HeatKernel.ClassicalGroups
