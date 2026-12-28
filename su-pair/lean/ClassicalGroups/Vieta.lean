/-
Newton identities express every coefficient of the monic polynomial
with roots x_i as a smooth function of the first r power sums.
-/
import ClassicalGroups.Profiles

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar


variable {r : ℕ}

def elementary (x : Coord r) (k : ℕ) :=
  MvPolynomial.eval x (MvPolynomial.esymm (Fin r) ℝ k)

@[simp] theorem elementary_zero (x : Coord r) : elementary x 0 = 1 := by simp [elementary]

theorem elementary_eq (x : Coord r) (k : ℕ) :
    elementary x k = (univ.val.map x).esymm k := by
  rw [Finset.esymm_map_val]
  simp [elementary,MvPolynomial.esymm]

theorem elementary_step (x : Coord r) (k : ℕ) :
    (k:ℝ) * elementary x k = (-1:ℝ)^(k+1) *
      ∑ a ∈ (Finset.HasAntidiagonal.antidiagonal k).filter (fun p => p.1 < k),
        (-1:ℝ)^a.1 * elementary x a.1 * pS x a.2 := by
  have he := congrArg (MvPolynomial.eval x) (MvPolynomial.mul_esymm_eq_sum (Fin r) ℝ k)
  simpa only [map_mul,map_natCast,map_pow,map_neg,map_one,map_sum,elementary,
    MvPolynomial.psum,MvPolynomial.eval_X,pS] using he

def pick (r : ℕ) (k : ℕ) (x : Coord r) :=
  if h : k-1 < r then x ⟨k-1,h⟩ else 0

theorem pick_sum (x : Coord r) {k : ℕ} (ha : 0 < k) (hb : k ≤ r) :
    pick r k (sums r x) = pS x k := by
  simp [pick,sums,show k-1 < r by omega,show k-1+1 = k by omega]

theorem smooth_pick (r k : ℕ) : ContDiff ℝ 2 (pick r k) := by
  unfold pick
  split <;> fun_prop

theorem elementary_smooth (k : ℕ) (hk : k ≤ r) :
    ∃ F : Coord r → ℝ, ContDiff ℝ 2 F ∧ ∀ x : Coord r, F (sums r x) = elementary x k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k.eq_zero_or_pos with h|h
    · subst k
      exact ⟨fun _ => 1,contDiff_const,fun x => (elementary_zero x).symm⟩
    choose! F hF e using fun j (hj : j < k) => ih j hj (hj.le.trans hk)
    let S := (Finset.HasAntidiagonal.antidiagonal k).filter (fun p => p.1 < k)
    refine ⟨fun y => ((-1:ℝ)^(k+1) * ∑ a ∈ S,
      (-1:ℝ)^a.1 * F a.1 y * pick r a.2 y) / k,?_,fun x => ?_⟩
    · refine (contDiff_const.mul (ContDiff.sum (fun a ha => ?_))).div_const _
      exact (contDiff_const.mul (hF _ (mem_filter.mp ha).2)).mul (smooth_pick ..)
    rw [div_eq_iff (by positivity),mul_comm (elementary _ _),elementary_step]
    congr 1
    refine sum_congr rfl fun a ha => ?_
    have ht := (mem_filter.mp ha).2
    have hh := Finset.HasAntidiagonal.mem_antidiagonal.mp (mem_filter.mp ha).1
    rw [e a.1 ht,pick_sum x (by omega) (by omega)]

theorem root_relation (x : Coord r) (i : Fin r) :
    ∑ j ∈ range (r+1), (-1:ℝ)^j * (elementary x j * x i^(r-j)) = 0 := by
  have hh := congrArg (Polynomial.eval (x i))
    (Multiset.prod_X_sub_X_eq_sum_esymm (univ.val.map x))
  simp only [Polynomial.eval_prod,Multiset.map_map,Function.comp_def,Polynomial.eval_sub,
    Polynomial.eval_X,Polynomial.eval_C,← prod_eq_multiset_prod,Polynomial.eval_finsetSum,
    Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_neg,Polynomial.eval_one,
    Multiset.card_map,Finset.card_val,card_univ,Fintype.card_fin,← elementary_eq] at hh
  rw [← hh]
  exact prod_eq_zero (mem_univ i) (sub_self _)

theorem root_last (x : Coord r) (i : Fin r) :
    ∑ j : Fin r, (-((-1:ℝ)^(r-j.val) * elementary x (r-j.val))) * x i ^ (j:ℕ) = x i ^ r := by
  have he := root_relation x i
  rw [sum_range_succ'] at he
  simp only [Nat.sub_zero,elementary_zero,pow_zero,one_mul] at he
  rw [← sum_range_reflect _ r] at he
  rw [← Fin.sum_univ_eq_sum_range (fun j => (-1:ℝ)^(r-1-j+1) *
    (elementary x (r-1-j+1) * x i ^ (r-(r-1-j+1))))] at he
  rw [eq_neg_of_add_eq_zero_right he,← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [show r-1-j.val+1 = r-j.val by omega,show r-(r-j.val) = j.val by omega]
  ring
end Polar
end
end HeatKernel.ClassicalGroups
