/-
Leading Taylor data on a finite product, allowing all of its factors to
vanish. This will identify the Weyl denominator on every collision stratum.
-/
import FirstFoot.WeylFourier

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot.Weyl
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {n : ℕ} {T : ℝ} {u : Vec n}

structure Initial (f : ℝ → ℂ) (x : ℝ) (r : ℕ) (a : ℂ) : Prop where
  regular : ∀ k : ℕ, ContDiffAt ℝ k f x
  lower : ∀ k < r, iteratedDeriv k f x = 0
  top : iteratedDeriv r f x = r.factorial * a

theorem Initial.mul {f g : ℝ → ℂ} {x : ℝ} {r s : ℕ} {a b : ℂ}
    (hf : Initial f x r a) (hg : Initial g x s b) :
    Initial (fun y => f y * g y) x (r+s) (a*b) := by
  refine ⟨fun k => (hf.regular k).mul (hg.regular k),?_,?_⟩
  · intro k hk
    rw [iteratedDeriv_fun_mul (hf.regular k) (hg.regular k)]
    apply sum_eq_zero
    intro i hi
    rw [mem_range] at hi
    by_cases hl : i < r
    · rw [hf.lower i hl,mul_zero,zero_mul]
    rw [hg.lower _ (by omega),mul_zero]
  rw [iteratedDeriv_fun_mul (hf.regular (r+s)) (hg.regular (r+s)),
    sum_eq_single_of_mem r (mem_range.mpr (by omega))]
  · have he : (((r+s).choose r:ℂ) * r.factorial * s.factorial) = (r+s).factorial := by
      have hh := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right r s)
      rw [Nat.add_sub_cancel_left] at hh
      exact_mod_cast hh
    rw [Nat.add_sub_cancel_left,hf.top,hg.top,← he]
    ring
  intro i hm hi
  rw [mem_range] at hm
  rcases hi.lt_or_gt with hl|hl
  · rw [hf.lower i hl,mul_zero,zero_mul]
  rw [hg.lower _ (by omega),mul_zero]

theorem Initial.prod {α : Type} (S : Finset α) {f : α → ℝ → ℂ} {x : ℝ}
    {r : α → ℕ} {a : α → ℂ} (h : ∀ i ∈ S, Initial (f i) x (r i) (a i)) :
    Initial (fun y => ∏ i ∈ S, f i y) x (∑ i ∈ S, r i) (∏ i ∈ S, a i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [prod_empty,sum_empty]
    exact ⟨fun k => contDiffAt_const,fun k hk => (Nat.not_lt_zero k hk).elim,by simp⟩
  | @insert i S hi ih =>
    simp only [prod_insert hi,sum_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem osc_deriv (k : ℤ) (x : ℝ) :
    HasDerivAt (oscillation k) (freq k * oscillation k x) x := by
  simpa only [oscillation,mul_one,mul_comm (Complex.exp _),Complex.ofReal_one] using!
    (((hasDerivAt_id' x).ofReal_comp.const_mul (freq k)).cexp)

theorem osc_iter (k : ℤ) (r : ℕ) :
    iteratedDeriv r (oscillation k) = fun x => (freq k)^r * oscillation k x := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ,ih]
    funext x
    rw [((osc_deriv k x).const_mul ((freq k)^r)).deriv,pow_succ,mul_assoc]

end
end HeatKernel.FirstFoot.Weyl
