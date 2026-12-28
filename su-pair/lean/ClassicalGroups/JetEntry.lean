/-
Removing the common Gaussian jet from each column. The coefficients are
polynomials over the ground field, so their complex extensions are explicit.
-/
import ClassicalGroups.CentralLaw
import FirstFoot.LatLiftSum

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.ShortTime
noncomputable section

open Wronskians Gaussian Lattice

variable {n : ℕ} {T t : ℝ} {z : ℂ}


def B {K : Type*} [_root_.Field K] (q r : ℕ) (k z : K) :=
  ∑ l ∈ range (q+1), (r.choose l : K) * k^(r-l) * (-2*z*k)^(q-l) / ↑(q-l).factorial

theorem B_zero {K : Type*} [_root_.Field K] (q r : ℕ) (z : K) :
    B q r 0 z = if r = q then 1 else 0 := by
  unfold B
  rw [sum_eq_single_of_mem q (mem_range.mpr (by omega))]
  · rcases lt_trichotomy r q with h|h|h
    · simp [Nat.choose_eq_zero_of_lt h,h.ne]
    · simp [h]
    simp [h.ne',zero_pow (Nat.sub_pos_of_lt h).ne']
  intro l hl h
  have hp : q-l ≠ 0 := by simp only [mem_range] at hl; omega
  simp [zero_pow hp]

theorem exp_linear (a b : ℝ) (q : ℕ) :
    iteratedDeriv q (fun x => exp (a*x+b)) = fun x => a^q * exp (a*x+b) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [iteratedDeriv_succ,ih]
    funext x
    refine (((((hasDerivAt_id' x).const_mul a).add_const b).exp).const_mul (a^q)).deriv.trans ?_
    ring

theorem B_jet (q r : ℕ) (k T : ℝ) :
    iteratedDeriv q (fun s => (k+s)^r * exp (-T*(k+s)^2) * exp (T*s^2)) 0 =
      (q.factorial:ℝ) * exp (-T*k^2) * B q r k T := by
  have h : (fun s => (k+s)^r * exp (-T*(k+s)^2) * exp (T*s^2)) =
      fun s => (k+s)^r * exp ((-2*T*k)*s + -T*k^2) := by
    funext s; rw [mul_assoc,← exp_add]; congr 2; ring
  rw [h,iteratedDeriv_fun_mul (by fun_prop) (by fun_prop),B,mul_sum]
  apply sum_congr rfl
  intro l hl
  simp only [iteratedDeriv_comp_const_add _ (fun u : ℝ => u^r),exp_linear,iteratedDeriv_pow,
    zero_add,add_zero,mul_zero,zero_add,Nat.descFactorial_eq_factorial_mul_choose]
  have hn := Nat.choose_mul_factorial_mul_factorial (show l ≤ q by simp at hl;omega)
  push_cast
  rw [← hn]
  push_cast
  have hf : ((q-l).factorial:ℝ) ≠ 0 := by positivity
  field_simp


def U (T : ℝ) (l q : ℕ) :=
  (q.choose l:ℝ) * iteratedDeriv (q-l) (fun s => exp (T*s^2)) 0 / ↑q.factorial

theorem U_diag (T : ℝ) (q : ℕ) : U T q q = (q.factorial:ℝ)⁻¹ := by simp [U]

theorem U_lower {l q : ℕ} (h : q < l) (T : ℝ) : U T l q = 0 := by
  simp [U,Nat.choose_eq_zero_of_lt h]

theorem B_entry {q : ℕ} (hq : q < n) (r : ℕ) (k T : ℝ) :
    exp (-T*k^2) * B q r k T = ∑ l ∈ range n, entry T k l r * U T l q := by
  rw [← sum_subset (range_mono (show q+1 ≤ n from hq))
    (fun l _ h => by rw [U_lower (by simp at h; omega),mul_zero])]
  have h := B_jet q r k T
  rw [iteratedDeriv_fun_mul (by fun_prop) (by fun_prop),mul_assoc] at h
  have hf : (q.factorial:ℝ) ≠ 0 := by positivity
  rw [← mul_right_inj' hf,← h,mul_sum]
  apply sum_congr rfl
  intro l _
  simp only [iteratedDeriv_comp_const_add _ (fun u : ℝ => u^r * exp (-T*u^2)),
    entry_eq,add_zero,U]
  field_simp
end
end HeatKernel.FirstFoot.ShortTime
