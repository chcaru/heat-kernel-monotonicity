/-
The first nonconstant level of the Casimir. The shifted weights are
integer lists with distinct entries. Their variance increases when
the differences between adjacent entries increase.
-/
import MatrixHeat.Evaluation
import FirstFoot.TorusLaplacian
import Mathlib.Data.Fin.Tuple.Sort

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Gaussian Lattice RayCount Laurent Contour Sampling

variable {n : ℕ}

def gap (n : ℕ) : ℝ := ((n:ℝ)^2 - 1)/n

def step (n k : ℕ) : Fin n → ℤ :=
  fun i => staircase n i + if i.val < k then 1 else 0

def deltaSq (m : Fin n → ℤ) (i j : Fin n) : ℝ := ((m i:ℝ) - m j)^2

theorem spread (m : Fin n → ℤ) :
    ∑ i, ∑ j, deltaSq m i j = 2*(n:ℝ)*(casimir m + rhoSq n) := by
  by_cases hn : n = 0
  · subst n
    simp
  have hp : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  simp only [deltaSq,sub_sq,sum_add_distrib,sum_sub_distrib,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,← sum_mul,
    casimir,squares,Int.cast_sum]
  field_simp
  ring

theorem translate (m : Fin n → ℤ) (c : ℤ) :
    casimir (fun i => m i + c) = casimir m := by
  by_cases hn : n = 0
  · subst n
    simp [casimir,squares]
  have he : ∀ i j : Fin n, deltaSq (fun i => m i + c) i j = deltaSq m i j := by
    intro i j
    simp only [deltaSq,Int.cast_add,add_sub_add_right_eq_sub]
  have ht := spread (fun i => m i + c)
  simp only [he,spread] at ht
  exact (add_right_cancel (mul_left_cancel₀ (by positivity : 2*(n:ℝ) ≠ 0) ht)).symm

theorem strict_level {m p : Fin n → ℤ} (hp : Antitone p)
    (h : Antitone (fun i => m i - p i)) (i j : Fin n)
    (hne : m i - p i ≠ m j - p j) : casimir p < casimir m := by
  have hd (a b : Fin n) (hab : a ≤ b) :
      deltaSq p a b ≤ deltaSq m a b ∧
      (m a - p a ≠ m b - p b → deltaSq p a b < deltaSq m a b) := by
    have hab' : m b - p b ≤ m a - p a := h hab
    have ha := hp hab
    have h₀ : (0:ℝ) ≤ (p a:ℝ)-p b := sub_nonneg.mpr (by exact_mod_cast ha)
    have h₁ : (p a:ℝ)-p b ≤ (m a:ℝ)-m b := by
      exact_mod_cast (show p a - p b ≤ m a - m b by omega)
    refine ⟨pow_le_pow_left₀ h₀ h₁ 2,fun hn => ?_⟩
    have he : (p a:ℝ)-p b < (m a:ℝ)-m b := by
      exact_mod_cast (show p a - p b < m a - m b by omega)
    exact pow_lt_pow_left₀ he h₀ (by decide : (2:ℕ) ≠ 0)
  have all (a b : Fin n) :
      deltaSq p a b ≤ deltaSq m a b ∧
      (m a - p a ≠ m b - p b → deltaSq p a b < deltaSq m a b) := by
    rcases le_total a b with ha|ha
    · exact hd a b ha
    have h' (v : Fin n → ℤ) : deltaSq v a b = deltaSq v b a := sub_sq_comm _ _
    rw [h' p,h' m]
    exact ⟨(hd b a ha).1,fun he => (hd b a ha).2 he.symm⟩
  have hs : ∑ a, ∑ b, deltaSq p a b < ∑ a, ∑ b, deltaSq m a b :=
    sum_lt_sum (fun a _ => sum_le_sum fun b _ => (all a b).1)
      ⟨i,mem_univ _,sum_lt_sum (fun b _ => (all i b).1) ⟨j,mem_univ _,(all i j).2 hne⟩⟩
  rw [spread,spread] at hs
  exact lt_of_add_lt_add_right (lt_of_mul_lt_mul_left hs (by positivity))

theorem stair_val (i : Fin n) :
    (staircase n i:ℝ) = (n:ℝ)-1-i.val := by
  have he : staircase n i = (n:ℤ)-1-i.val := by
    simp only [staircase,consecutive]
    omega
  rw [he]
  push_cast
  rfl

theorem prefix_sum {k : ℕ} (hk : k ≤ n) (f : ℕ → ℝ) :
    ∑ i : Fin n, (if i.val < k then f i.val else 0) = ∑ i ∈ range k, f i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then f i else 0),← sum_filter]
  have he : (range n).filter (fun i => i < k) = range k := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [he]

theorem step_energy (hn : 0 < n) {k : ℕ} (hk : k ≤ n) :
    casimir (step n k) = k*((n:ℝ)-k)*(n+1)/n := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hc (i : Fin n) : (step n k i:ℝ) =
      (staircase n i:ℝ) + if i.val < k then 1 else 0 := by
    simp only [step,Int.cast_add,apply_ite ((↑) : ℤ → ℝ),Int.cast_one,Int.cast_zero]
  have hs : (∑ i, (step n k i:ℝ)) = (∑ i, (staircase n i:ℝ)) + k := by
    simp only [hc,sum_add_distrib,prefix_sum hk (fun _ => 1),sum_const,card_range,
      nsmul_eq_mul,mul_one]
  have hi : ∑ i ∈ range k, (i:ℝ) = k*((k:ℝ)-1)/2 := by
    clear * - k
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,ih,Nat.cast_succ]; ring
  have hp (i : Fin n) :
      (step n k i:ℝ)^2 = (staircase n i:ℝ)^2 +
        if i.val < k then 2*((n:ℝ)-1-i.val)+1 else 0 := by
    rw [hc,stair_val]
    split <;> ring
  have hq : squares (step n k) = squares (staircase n) + k*(2*(n:ℝ)-k) := by
    unfold squares
    simp only [hp,sum_add_distrib]
    rw [prefix_sum hk (fun i => 2*((n:ℝ)-1-i)+1)]
    simp only [sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,card_range,
      nsmul_eq_mul,hi]
    ring
  have hz := casimir_trivial hn
  rw [casimir,Int.cast_sum,(stair_sums n).1] at hz
  rw [casimir,hq,Int.cast_sum,hs,(stair_sums n).1]
  field_simp at hz ⊢
  linear_combination (n:ℝ)*hz

theorem step_min (hn : 0 < n) {k : ℕ} (hk : 0 < k) (hl : k < n) :
    gap n ≤ casimir (step n k) ∧
    (casimir (step n k) = gap n ↔ k = 1 ∨ k = n-1) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hl' : (k:ℝ)+1 ≤ n := by exact_mod_cast hl
  have he : casimir (step n k) - gap n =
      ((k:ℝ)-1)*(n-k-1)*(n+1)/n := by
    rw [step_energy hn hl.le,gap]
    ring
  constructor
  · rw [← sub_nonneg,he]
    exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)) hp.le
  rw [← sub_eq_zero,he,div_eq_zero_iff,mul_eq_zero,mul_eq_zero]
  have h1 : (k:ℝ)-1 = 0 ↔ k = 1 := by rw [sub_eq_zero]; exact_mod_cast Iff.rfl
  have h2 : (n:ℝ)-k-1 = 0 ↔ k = n-1 := by
    rw [show (n:ℝ)-k-1 = 0 ↔ n = (k:ℝ)+1 by constructor <;> intro <;> linarith]
    exact (show (n:ℝ) = k+1 ↔ n = k+1 by norm_cast).trans (by omega)
  simp only [h1,h2,(by positivity : (n:ℝ)+1 ≠ 0),hp.ne',or_false]

end
end HeatKernel.FirstFoot.CommonRay
