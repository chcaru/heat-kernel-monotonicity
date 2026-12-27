/-
Absorb exponential growth of a polynomial in the angles by using
half of the time in the Gaussian. The bound is uniform in the turns.
-/
import FirstFoot.WeylPolynomial

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Weyl
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {n : ℕ} {t : ℝ} {u : Vec n}

theorem height_sq (hn : 0 < n) (m : Fin n → ℤ) : (height m:ℝ)^2 ≤ squares m := by
  obtain ⟨i,_,hi⟩ := exists_mem_eq_sup univ ⟨⟨0,hn⟩,mem_univ _⟩ (fun i => (m i).natAbs)
  rw [height,hi,Nat.cast_natAbs,Int.cast_abs,sq_abs]
  exact single_le_sum (f := fun i => (m i:ℝ)^2) (fun _ _ => sq_nonneg _) (mem_univ i)

def loss (n : ℕ) (h : ℤ) (t : ℝ) :=
  8*(n:ℝ)^4/t + t/2*((h:ℝ)^2/n + rhoSq n)

theorem absorb (hn : 0 < n) (ht : 0 < t) (m : Fin n → ℤ) :
    (2*height m*n:ℕ) * (2*n:ℝ) + (-t)*casimir m ≤
      loss n (∑ i, m i) t + (-(t/2))*casimir m := by
  have h : 0 ≤ 8*(n:ℝ)^4/t + t/2*(height m:ℝ)^2 - 4*n^2*(height m:ℝ) := by
    rw [show 8*(n:ℝ)^4/t + t/2*(height m:ℝ)^2 - 4*n^2*(height m:ℝ) =
        (t*height m-4*(n:ℝ)^2)^2/(2*t) by field_simp; ring]
    positivity
  unfold loss casimir
  push_cast
  linarith [mul_le_mul_of_nonneg_left (height_sq hn m) ht.le]

theorem exp_bound (hn : 0 < n) (ht : 0 < t) (m : Fin n → ℤ) :
    (2*n:ℝ)^(2*height m*n) * exp (-t*casimir m) ≤
      exp (loss n (∑ i, m i) t) * exp (-(t/2)*casimir m) := by
  have h : 2*(n:ℝ) ≤ exp (2*n) := by linarith [Real.add_one_le_exp (2*n)]
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h _)
    (exp_pos _).le) ?_
  rw [← exp_nat_mul,← exp_add,← exp_add,exp_le_exp]
  exact absorb hn ht m

theorem weight_drop (hn : 0 < n) (ht : 0 < t) (m : Fin n → ℤ) :
    ‖weight t m‖ * (2*n:ℝ)^(2*height m*n) ≤
      exp (loss n (∑ i, m i) t) * ‖weight (t/2) m‖ := by
  simp only [weight,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  rw [mul_assoc,mul_comm (exp _),mul_left_comm (exp _)]
  exact mul_le_mul_of_nonneg_left (exp_bound hn ht m) (norm_nonneg _)

end
end HeatKernel.FirstFoot.Weyl
