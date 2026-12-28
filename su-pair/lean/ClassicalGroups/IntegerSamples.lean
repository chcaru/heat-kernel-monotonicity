/-
Recover integer coefficients from several exact evaluations at distinct nonzero powers of two.
-/
import ClassicalGroups.Monomials

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.CentralCheck
noncomputable section

open ShortTime

variable {m n i j k w q r : ℕ} {t T : ℝ}

open Polynomial

theorem roots_dvd {P : ℤ[X]} {z : ℕ → ℤ} (hz : Function.Injective z)
    (s : Finset ℕ) (h : ∀ i ∈ s, P.eval (z i) = 0) :
    (∏ i ∈ s, (X - C (z i))) ∣ P := by
  induction s using Finset.induction_on generalizing P with
  | empty => simp
  | @insert i s hi ih =>
    have hd : X-C (z i) ∣ P := dvd_iff_isRoot.mpr (h _ (mem_insert_self _ _))
    obtain ⟨Q,rfl⟩ := hd
    rw [prod_insert hi]
    apply mul_dvd_mul dvd_rfl
    apply ih
    intro j hj
    have he := h j (mem_insert_of_mem hj)
    rw [eval_mul,eval_sub,eval_X,eval_C] at he
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (fun e => hi (hz e ▸ hj)))

theorem product_dvd {P : ℤ[X]} {z : ℕ → ℤ} (hz : Function.Injective z)
    (h : ∀ i < n, P.eval (z i) = 0) : (∏ i ∈ range n, z i) ∣ P.eval 0 := by
  obtain ⟨Q,hQ⟩ := roots_dvd (P:=P) hz (range n) fun i hi => h i (mem_range.mp hi)
  rw [hQ,eval_mul,eval_prod]
  simp only [eval_sub,eval_X,eval_C,zero_sub]
  exact dvd_mul_of_dvd_left (prod_dvd_prod_of_dvd _ _ (fun i _ => dvd_neg.mpr dvd_rfl)) _

def horner : Coeffs → ℤ[X]
  | [] => 0
  | a::l => C a + X * horner l

theorem horner_eval (l : Coeffs) (x : ℤ) : (horner l).eval x = code x l := by
  induction l with
  | nil => simp [horner,code]
  | cons a l ih => simp [horner,code,ih]

variable {b : ℤ} {z : ℕ → ℤ}

theorem origin {v : ℕ → ℤ} {l : Coeffs} (hz : Function.Injective z)
    (he : ∀ k < m, ∑ i ∈ range (n+1), v i*z k^i = code (z k) l) :
    v 0 ≡ head l [ZMOD ∏ k ∈ range m, z k] := by
  let P : ℤ[X] := horner l - ∑ i ∈ range (n+1), C (v i)*X^i
  have h (k : ℕ) (hk : k < m) : P.eval (z k) = 0 := by
    simp only [P,eval_sub,horner_eval,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,
      he k hk,sub_self]
  rw [Int.modEq_iff_dvd]
  have hh : P.eval 0 = head l - v 0 := by
    unfold P
    rw [eval_sub,horner_eval,eval_finsetSum,sum_range_succ']
    cases l <;> simp [code,head]
  rw [← hh]
  exact product_dvd hz h
end
end HeatKernel.FirstFoot.CentralCheck
