/-
A weighted bound shared by the three differentiated tails from width three.
The ten labels at width three are retained for the majorant only.
-/
import SU4.Cost

open Real Finset Filter
open scoped Topology Matrix.Norms.L2Operator

namespace HeatKernel.FirstFoot.Witness
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling
open Turns Weyl MatrixHeat CommonRay

def mass (N : ℕ) := ∑ d ∈ shell N, d.major
def bound (N : ℕ) (x : ℝ) :=
  ((N:ℝ)+1)^2 * (((N:ℝ)+3)^6 / 324)^2 * (4.4*N) * x^(2*N*(N+6))

lemma q_simple : q ≤ 11/16 := by linarith [q_bounds.2]

theorem mass3 :
    mass 3 = 13.2 * (2592*q^55 + 4096*q^60 + 800*q^63 + 4050*q^64 +
        7200*q^71 + 2500*q^84) := by
  rw [mass,shell3]
  norm_num [Label.major,Label.D,Label.L,Label.P]
  ring

theorem third : mass 3 < 51/10^6 := by
  rw [mass3]
  have h := q_pos
  calc
    _ ≤ 13.2 * (2592*(11/16:ℝ)^55 + 4096*(11/16:ℝ)^60 + 800*(11/16:ℝ)^63 +
        4050*(11/16:ℝ)^64 + 7200*(11/16:ℝ)^71 + 2500*(11/16:ℝ)^84) := by
      have := q_simple
      gcongr
    _ < _ := by norm_num

theorem mass_bound (N : ℕ) : mass N ≤ bound N q := by
  let c := (((N:ℝ)+3)^6 / 324)^2 * (4.4*N) * q^(2*N*(N+6))
  have hq := q_pos
  have hc : 0 ≤ c := by unfold c; positivity
  calc
    _ ≤ ∑ _ ∈ shell N, c := by
      apply sum_le_sum
      intro d hd
      have he := (mem_shell d N).mp hd
      have h := pow_le_pow_of_le_one hq.le q_top d.gap
      have hp := d.pos
      rw [Label.major]
      unfold c
      rw [← he]
      gcongr
      exact dim_bound d
    _ = ((shell N).card:ℝ)*c := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ((N:ℝ)+1)^2*c :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast card_shell N) hc
    _ = _ := by unfold c bound; ring

theorem fourth : bound 4 q < 56/10^7 := by
  calc
    _ ≤ bound 4 (11/16) := by
      have := q_pos
      unfold bound
      gcongr
      exact q_simple
    _ < _ := by norm_num [bound]

theorem bound_ratio {N : ℕ} (h : 4 ≤ N) :
    bound (N+1) q ≤ (1/2000) * bound N q := by
  have he : 2*(N+1)*(N+1+6) = 2*N*(N+6)+(4*N+14) := by ring
  have hq := q_pos
  have hl : q^(4*N+14) ≤ (11/16:ℝ)^30 :=
    (pow_le_pow_of_le_one hq.le q_top (by omega : 30 ≤ 4*N+14)).trans
      (pow_le_pow_left₀ hq.le q_simple _)
  have hN : (4:ℝ) ≤ N := by exact_mod_cast h
  have h₁ : (N:ℝ)+1+1 ≤ 1.25*(N+1) := by linarith
  have h₂ : (N:ℝ)+1+3 ≤ 1.25*(N+3) := by linarith
  have h₃ : (N:ℝ)+1 ≤ 1.25*N := by linarith
  unfold bound
  rw [he,pow_add,Nat.cast_add,Nat.cast_one]
  calc
    _ ≤ (1.25*((N:ℝ)+1))^2 * ((1.25*((N:ℝ)+3))^6 / 324)^2 * (4.4*(1.25*N)) *
        (q^(2*N*(N+6))*(11/16:ℝ)^30) := by gcongr
    _ = ((1.25:ℝ)^15 * (11/16:ℝ)^30) * bound N q := by
      unfold bound
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by unfold bound; positivity)

def factor (n : ℕ) := n * ((n:ℝ)+4) / 21
def budget (n : ℕ) := mass n * factor n

theorem nonneg (N : ℕ) : 0 ≤ mass N := by
  have := q_pos
  exact sum_nonneg (fun d _ => by unfold Label.major; positivity)

theorem budget_nn (N : ℕ) : 0 ≤ budget N := by
  unfold budget factor
  have := nonneg N
  positivity

theorem growth {n : ℕ} (hn : 4 ≤ n) :
    bound (n+1) q * factor (n+1) ≤ (1/1000)* (bound n q * factor n) := by
  have h : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hf : factor (n+1) ≤ 2 * factor n := by
    unfold factor
    push_cast
    nlinarith
  have := q_pos
  calc
    _ ≤ (1/2000)*bound n q * (2*factor n) :=
      mul_le_mul (bound_ratio hn) hf (by unfold factor; positivity) (by unfold bound; positivity)
    _ = _ := by ring

theorem rest (k : ℕ) : budget (k+4) ≤ 86/10^7 * (1/1000:ℝ)^k := by
  apply (mul_le_mul_of_nonneg_right (mass_bound _) (show 0 ≤ factor (k+4) by
    unfold factor; positivity)).trans
  induction k with
  | zero =>
    simp only [zero_add,pow_zero,mul_one]
    calc
      _ ≤ 56/10^7 * factor 4 :=
        mul_le_mul_of_nonneg_right fourth.le (by norm_num [factor])
      _ ≤ _ := by norm_num [factor]
  | succ k ih =>
    rw [show k+1+4 = k+4+1 by omega]
    apply (growth (by omega)).trans
    apply (mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ) ≤ 1/1000)).trans
    rw [pow_succ]
    exact le_of_eq (by ring)

theorem geometric : HasSum (fun k : ℕ => 86/10^7*(1/1000:ℝ)^k) (86/10^7*(1-1/1000:ℝ)⁻¹) :=
  (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

theorem summable_budget : Summable budget :=
  (summable_nat_add_iff 4).mp
    (.of_nonneg_of_le (fun _ => budget_nn _) rest geometric.summable)

theorem tail_budget : ∑' k : ℕ, budget (k+3) < 6/10^5 := by
  have hs := (summable_nat_add_iff 3).mpr summable_budget
  have h := hasSum_le rest ((summable_nat_add_iff 4).mpr summable_budget).hasSum geometric
  have hh : budget 3 = mass 3 := by norm_num [budget,factor]
  rw [← hs.sum_add_tsum_nat_add 1,sum_range_one]
  simp only [show (0:ℕ)+3 = 3 by decide, add_assoc, show (1:ℕ)+3=4 by decide,hh]
  linarith [third]

theorem factor_le (n : ℕ) (hn : 3 ≤ n) : 1 ≤ factor n ∧ 4.4*n ≤ 13.2*factor n := by
  have h : (3:ℝ) ≤ n := by exact_mod_cast hn
  unfold factor
  constructor <;> nlinarith

theorem fits (n : ℕ) (hn : 3 ≤ n) : mass n ≤ budget n :=
  le_mul_of_one_le_right (nonneg _) (factor_le n hn).1

theorem summable_mass : Summable mass :=
  (summable_nat_add_iff 3).mp
    (.of_nonneg_of_le (fun _ => nonneg _) (fun n => fits (n+3) (by omega))
      ((summable_nat_add_iff 3).mpr summable_budget))

end
end HeatKernel.FirstFoot.Witness
