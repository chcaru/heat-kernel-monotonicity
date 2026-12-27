/-
The denominator of the character is evaluated directly at collisions.
There is no limiting ratio in the definition of the spectral series.
-/
import FirstFoot.WeylConfluent
import FirstFoot.WeylKernel

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot.Weyl
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {n : ℕ} {T : ℝ} {u : Vec n}

open Complex (I)

theorem phase_pairs (p : Fin n → ℂ) :
    (∏ i, ∏ j ∈ Ioi i, p i * p j) = (∏ i, p i)^(n-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : (∏ i, ∏ j ∈ Ioi i, p i * p j) =
        (∏ j : Fin n, p 0 * p j.succ) *
        (∏ i : Fin n, ∏ j ∈ Ioi i, p i.succ * p j.succ) := by
      have hh {m : ℕ} (i : Fin m) : Ioi i = univ.filter fun j => i < j := by ext; simp
      simp only [hh,prod_filter]
      rw [Fin.prod_univ_succ]
      congr 1
      · rw [Fin.prod_univ_succ]
        simp
      refine prod_congr rfl fun i _ => ?_
      rw [Fin.prod_univ_succ]
      simp [Fin.succ_lt_succ_iff]
    rw [he,ih (fun i => p i.succ),prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
      Fin.prod_univ_succ p,Nat.add_sub_cancel,mul_pow]
    cases n with
    | zero => simp
    | succ n => simp only [Nat.add_sub_cancel,pow_succ]; ring

theorem pair_total (hu : ∑ i, u i = 0) :
    (∏ i, ∏ j ∈ Ioi i, diffFactor (u i) (u j)) = (2*I)^degree n * (sine u:ℂ) := by
  have hp : (∏ i, half (u i)) = 1 := by
    simp only [half,← Complex.exp_sum,← mul_sum,← Complex.ofReal_sum,hu,
      Complex.ofReal_zero,mul_zero,Complex.exp_zero]
  have he : (∏ i : Fin n, ∏ _ ∈ Ioi i, (2*I:ℂ)) = (2*I)^degree n := by
    rw [← degree_sum,← prod_pow_eq_pow_sum]
    refine prod_congr rfl fun i _ => ?_
    simp [consecutive]
  have hf : (∏ i, ∏ j ∈ Ioi i, (Lattice.factor (u i-u j):ℂ)) = (sine u:ℂ) := by
    have hh (i : Fin n) : Ioi i = univ.filter fun j => i < j := by ext; simp
    simp only [Lattice.sine,hh,prod_filter,Complex.ofReal_prod,apply_ite Complex.ofReal,Complex.ofReal_one]
  have hpairs := phase_pairs (fun i => half (u i))
  simp only [diffFactor,prod_mul_distrib] at he hpairs ⊢
  rw [he,hpairs,hp,hf,one_pow,mul_one]

theorem denominator (hu : ∑ i, u i = 0) :
    (jets u (staircase n)).det = (2*I)^degree n * normal u := by
  rw [confluent,prod_mul_distrib,pair_total hu,normal,factors,Complex.ofReal_mul,Complex.ofReal_prod]
  rw [mul_left_comm]
  simp only [Complex.ofReal_natCast]

theorem denominator_ne (hu : ∑ i, u i = 0) : (jets u (staircase n)).det ≠ 0 := by
  rw [denominator hu]
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero two_ne_zero Complex.I_ne_zero))
    (Complex.ofReal_ne_zero.mpr (normal_ne u))

theorem character_ratio (hu : ∑ i, u i = 0) (m : Fin n → ℤ) :
    character u m = (jets u m).det / (jets u (staircase n)).det := by
  rw [character,denominator hu]

end
end HeatKernel.FirstFoot.Weyl
