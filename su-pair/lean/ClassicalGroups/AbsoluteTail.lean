/-
Uniform convergence on the complex disk. Only the non-unit shifts enter the error.
-/
import ClassicalGroups.ColumnWindow

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.EarlyPeak
noncomputable section

open Wronskians ShortTime
open Lattice (Fiber)

variable {m n q r : ℕ} {T t : ℝ} {z : ℂ}


theorem theta_bound (n : ℕ) : theta^n ≤ exp n := by
  have ht : 0 ≤ theta := one_gauss.nonneg (fun _ => (exp_pos _).le)
  simpa only [← exp_nat_mul,mul_one] using pow_le_pow_left₀ ht theta_le n

theorem summing {ι : Type*} (A : ι → ℂ → ℂ) (s : Finset ι) (e : ι → (Fin n → ℤ))
    (he : Function.Injective e) {C : ℝ} (hc : 0 ≤ C) {a : ℂ} {r : ℝ}
    (hd : ∀ i, Differentiable ℂ (A i))
    (h : ∀ i, i ∉ s → ∀ x ∈ Metric.ball a r, ‖A i x‖ ≤ C * exp (-cost (e i))) :
    AnalyticBound (fun x => (∑' i, A i x) - ∑ i ∈ s, A i x) a r (C * exp n) := by
  let κ := ↑(s : Set ι)ᶜ
  let g := fun i : κ => e i.val
  have hg : Function.Injective g := he.comp Subtype.val_injective
  have hu := (gauss n).mul_left (C)
  have hs := hu.summable.comp_injective hg
  have hb (x : ℂ) (hx : x ∈ Metric.ball a r) := fun i : κ =>
    h i.val (show i.val ∉ s from i.property) x hx
  have hm (x : ℂ) (hx : x ∈ Metric.ball a r) :=
    Summable.of_norm_bounded (f := fun i : κ => A i.val x) hs (hb x hx)
  have heq : Set.EqOn (fun x => (∑' i, A i x) - ∑ i ∈ s, A i x)
      (fun x => ∑' i : κ, A i.val x) (Metric.ball a r) := by
    intro x hx
    have ha := HasSum.add_compl (s.hasSum (fun i => A i x)) (hm x hx).hasSum
    simp only [ha.tsum_eq,add_sub_cancel_left]
  constructor
  · refine (Complex.differentiableOn_tsum_of_summable_norm
      (F := fun i : κ => A i.val) hs (fun i => (hd _).differentiableOn)
      Metric.isOpen_ball (fun i x hx => hb x hx i)).congr heq
  intro x hx
  rw [heq hx]
  refine (norm_tsum_le_tsum_norm (hm x hx).norm).trans ?_
  exact ((hm x hx).norm.tsum_le_tsum_of_inj g hg (fun _ _ => by positivity)
    (hb x hx) hu.summable).trans (hu.tsum_eq.trans_le (mul_le_mul_of_nonneg_left (theta_bound n) hc))



theorem analytic_tail (w : Range n T) :
    AnalyticBound (fun z => (∑' v : Fiber n 1, ShortTime.atom v z) - laguerre n z)
      T 1 (exp (exponent T)*exp n) := by
  have h := summing (fun v : Fiber n 1 => ShortTime.atom v) (univ.map ⟨unitLift,inj_lift⟩)
    Subtype.val Subtype.val_injective (exp_pos (exponent T)).le
    (a := (T:ℂ)) (r := 1) atom_diff
    (fun v hv _ hz => tail_point w v (le_of_not_gt fun he => hv (by
      obtain ⟨i,hi⟩ := short_one v (by norm_num;linarith)
      exact mem_map.mpr ⟨i,mem_univ _,hi.symm⟩)) hz)
  simp only [sum_map,Function.Embedding.coeFn_mk,ground] at h
  exact h

theorem factor_norm (w : Range n T) (hz : z ∈ Metric.ball (T:ℂ) 1) :
    ‖reverseFactor n z‖ ≤ (n/(2*(T-1)))^(n-1) := by
  have ha := (w.disk hz).2.2.1
  have hb : 0 < T-1 := by linarith [w.size]
  rw [reverseFactor,norm_div,Complex.norm_natCast,norm_pow,norm_mul,norm_neg,Complex.norm_ofNat,
    div_pow]
  refine div_le_div₀ (by positivity) ?_ (by positivity) (by gcongr)
  exact_mod_cast (Nat.factorial_le_pow (n-1)).trans
    (Nat.pow_le_pow_left (Nat.sub_le n 1) (n-1))

def error (n : ℕ) (T : ℝ) := (n/(2*(T-1)))^(n-1) * (exp (exponent T) * exp n)

def remainder (n : ℕ) (z : ℂ) := reverseFactor n z *
  ((∑' v : Fiber n 1, ShortTime.atom v z)-laguerre n z)

theorem error_bound (w : Range n T) : AnalyticBound (remainder n) T 1 (error n T) := by
  constructor
  · refine DifferentiableOn.mul ?_ (analytic_tail w).1
    unfold reverseFactor
    refine DifferentiableOn.div (by fun_prop) (by fun_prop) fun z hz => pow_ne_zero _
      (mul_ne_zero (by norm_num) (w.disk hz).2.2.2)
  intro z hz
  rw [remainder,norm_mul]
  exact mul_le_mul (factor_norm w hz) ((analytic_tail w).2 _ hz) (norm_nonneg _)
    (by have : 0 < T-1 := by linarith [w.size]
        positivity)
end
end HeatKernel.FirstFoot.EarlyPeak
