/-
A summable lattice envelope and the rate of decay at the initial face.
-/
import ClassicalGroups.BridgeCost

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Bridge
noncomputable section

open Wronskians Radial
open Lattice (Fiber)

variable {n k : ℕ} {a c t T : ℝ} {x : Vec n}


open ShortTime (cost)

def count (n : ℕ) : ℝ := Fintype.card (Equiv.Perm (Fin n))
def rate (n : ℕ) (t : ℝ) := 1/(2*(n:ℝ)^2*t)
def bound (n : ℕ) (a T : ℝ) (k : ℤ) :=
  exp (-(rate n T)*(k:ℝ)^2+n*(a*|(k:ℝ)|))
def envelope (a T : ℝ) (v : Fiber n 0) :=
  count n * ∏ i, bound n a T (v.val i)

theorem rate_pos (hn : 0 < n) (ht : 0 < t) : 0 < rate n t := by unfold rate; positivity

theorem bound_sum (hn : 0 < n) (a : ℝ) (hT : 0 < T) : Summable (bound n a T) := by
  have hp := rate_pos hn hT
  refine ((Gaussian.atom_sum 0 0 0 (n*a) hp).add (Gaussian.atom_sum 0 0 0 (-(n*a)) hp)).of_nonneg_of_le (fun k => (exp_pos _).le) (fun k => ?_)
  simp only [Gaussian.atom,Gaussian.wave,zero_mul,add_zero,
    pow_zero,one_mul,bound]
  rcases le_total 0 (k:ℝ) with hk|hk
  · exact le_add_of_le_of_nonneg (by rw [abs_of_nonneg hk];apply le_of_eq;congr 1;ring)
      (exp_pos _).le
  exact le_add_of_nonneg_of_le (exp_pos _).le (by rw [abs_of_nonpos hk];apply le_of_eq;congr 1;ring)

theorem envelope_sum (hn : 0 < n) (a : ℝ) (hT : 0 < T) :
    Summable (envelope (n:=n) a T) := by
  have hs := Lattice.independent (n:=n) (f := fun _ => bound n a T)
    (fun _ => (bound_sum hn a hT).hasSum)
  exact (hs.summable.subtype (fun v => ∑ i, v i = 0)).mul_left (count n)

theorem envelope_nn (a T : ℝ) (v : Fiber n 0) : 0 ≤ envelope a T v :=
  mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun _ _ => (exp_pos _).le)

theorem D_bound (h : Alcove x) (v : Fin n → ℤ)
    (hs : 1 ≤ span a c t) (hu : span a c t ≤ a) :
    ‖D (location a c t v x)‖ ≤ count n * ∏ i, exp (n*(a*|(v i:ℝ)|)) := by
  rw [D,det,Matrix.det_apply]
  refine (norm_sum_le _ _).trans ?_
  rw [count,← card_univ,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun σ _ => ?_
  rw [norm_units_zsmul,norm_prod,← Equiv.prod_comp σ (fun i => exp (n*(a*|(v i:ℝ)|)))]
  apply prod_le_prod (fun i _ => norm_nonneg _)
  intro i _
  have ha : 0 < a := by linarith
  have hh (i : Fin n) : |location a c t v x i| ≤ exp (a*|(v i:ℝ)|) := by
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_mul,abs_of_pos (by linarith : 0 < span a c t)]
    linarith [h.small i,mul_le_mul_of_nonneg_right hu (abs_nonneg (v i:ℝ)),
      add_one_le_exp (a*|(v i:ℝ)|)]
  rw [Matrix.of_apply,norm_pow,Real.norm_eq_abs,exp_nat_mul]
  exact (pow_le_pow_left₀ (abs_nonneg _) (hh (σ i)) _).trans (pow_le_pow_right₀
    (one_le_exp_iff.mpr (by positivity)) (ShortTime.index_lt i).le)
end
end HeatKernel.FirstFoot.Bridge
