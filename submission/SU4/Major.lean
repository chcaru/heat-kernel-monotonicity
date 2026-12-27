/-
Use the same envelope at q for the numerical estimate, and at 4/5 to
justify local differentiability across the face v = 1.
-/
import SU4.Layer

open Real Finset Filter
open scoped Topology Matrix.Norms.L2Operator

namespace HeatKernel.FirstFoot.Witness
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling
open Turns Weyl MatrixHeat CommonRay


def reserve (x : ℝ) (n : ℕ) :=
  (∑ d ∈ shell n, d.D^2 * (4.4*d.L) * x^d.P) * factor n

lemma reserve_q (n : ℕ) : reserve q n = budget n := rfl

lemma reserve_nn {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ reserve x n :=
  mul_nonneg (sum_nonneg fun _ _ => by positivity) (by unfold factor; positivity)

lemma power_cost {x v : ℝ} (h₁ : q ≤ x) (h₂ : q*|v| ≤ x)
    {j p : ℕ} (hj : j ≤ p) : q^p * |v|^j ≤ x^p := by
  have h := q_pos
  rcases le_total |v| 1 with hv|hv
  · exact (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (abs_nonneg _) hv)).trans (pow_le_pow_left₀ h.le h₁ _)
  · calc
      _ ≤ q^p * |v|^p := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hv hj) (by positivity)
      _ ≤ x^p := by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h₂ p

def rawBand (n : ℕ) (v s : ℝ) := ∑ d ∈ shell n, d.raw v s
def bendBand (n : ℕ) (v s : ℝ) := ∑ d ∈ shell n, d.bend v s
def varyBand (n : ℕ) (v s : ℝ) := ∑ d ∈ shell n, d.vary v s

variable {n : ℕ} {v x : ℝ}

lemma raw_cost (hn : 3 ≤ n) (h₁ : q ≤ x) (h₂ : q*|v| ≤ x) (s : ℝ) :
    |rawBand n v s| ≤ reserve x n := by
  have h := q_pos
  have hx := h.trans_le h₁
  rw [rawBand,reserve,sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro d _
  have hp := d.pos
  rw [Label.raw,abs_mul,abs_mul,abs_of_pos (by positivity : 0 < d.D*q^d.P),abs_pow,
    mul_assoc d.D]
  calc
    _ ≤ d.D*x^d.P * (d.D * (4.4*d.L)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (power_cost h₁ h₂ (Nat.sub_le _ _)) hp.le)
        (d.eval_abs s) (abs_nonneg _) (by positivity)
    _ = d.D^2*(4.4*d.L)*x^d.P := by ring
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (factor_le n hn).1

lemma bend_cost (hn : 3 ≤ n) (h₁ : q ≤ x) (h₂ : q*|v| ≤ x) (s : ℝ) :
    |bendBand n v s| ≤ 13.2 * reserve x n := by
  have h := q_pos
  have hx := h.trans_le h₁
  rw [bendBand,reserve,sum_mul,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro d hd
  have he := (mem_shell d n).mp hd
  have hp := d.pos
  rw [Label.bend,abs_mul,abs_mul,abs_of_pos (by positivity : 0 < d.D*q^d.P),abs_pow,
    mul_assoc d.D]
  calc
    _ ≤ d.D*x^d.P * (d.D * (4.4*d.L)^2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (power_cost h₁ h₂ (Nat.sub_le _ _)) hp.le)
        (d.accel_abs s) (abs_nonneg _) (by positivity)
    _ = d.D^2*(4.4*d.L)*x^d.P*(4.4*n) := by rw [he]; ring
    _ ≤ d.D^2*(4.4*d.L)*x^d.P*(13.2*factor n) :=
      mul_le_mul_of_nonneg_left (factor_le n hn).2 (by positivity)
    _ = _ := by ring

lemma vary_cost (hn : 3 ≤ n) (h₁ : q ≤ x) (h₂ : q*|v| ≤ x) (s : ℝ) :
    |varyBand n v s| ≤ 84 * reserve x n := by
  have h := q_pos
  have hx := h.trans_le h₁
  rw [varyBand,reserve,sum_mul,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro d hd
  have he := (mem_shell d n).mp hd
  have hp := d.pos
  let p : ℝ := ((d.P-15:ℕ):ℝ)
  have hh : p ≤ 84 * factor n := by rw [← he]; exact d.price
  have hf : 0 ≤ factor n := by unfold factor; positivity
  rw [Label.vary,abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ d.D*q^d.P*p),
    abs_pow,mul_right_comm _ p,mul_assoc d.D]
  calc
    _ ≤ d.D*x^d.P*(84*factor n) * (d.D * (4.4*d.L)) :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (power_cost h₁ h₂ (Nat.sub_le _ _))
        hp.le) hh (by unfold p; positivity) (by positivity))
        (d.eval_abs s) (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- A rough summable estimate on the slightly larger strip. -/
lemma reserve_limit (n : ℕ) :
    reserve (4/5) n ≤ 5 * ((n:ℝ)+4)^17 * (4/5)^n := by
  let m : ℝ := (n:ℝ)+4
  let k := (m^6)^2 * (4.4*m) * (4/5:ℝ)^n
  have hm : 0 ≤ m := by unfold m; positivity
  have hk : 0 ≤ k := by unfold k; positivity
  have hn : (n:ℝ) ≤ m := by unfold m; linarith
  have hf : factor n ≤ m*m/21 := by unfold factor; gcongr
  rw [reserve]
  calc
    _ ≤ (∑ _ ∈ shell n, k) * (m*m/21) := by
      refine mul_le_mul ?_ hf (by unfold factor; positivity) (sum_nonneg fun _ _ => hk)
      apply sum_le_sum
      intro d hd
      have he := (mem_shell d n).mp hd
      have ha : d.D ≤ m^6 := by
        apply (dim_bound d).trans
        rw [he]
        exact (div_le_self (by positivity) (by norm_num)).trans
          (pow_le_pow_left₀ (by positivity) (by unfold m; linarith) _)
      have hp : n ≤ d.P := le_trans (by rw [he]; nlinarith) d.gap
      have hq := d.pos
      rw [he]
      unfold k
      exact mul_le_mul (by gcongr) (pow_le_pow_of_le_one (by norm_num) (by norm_num) hp)
        (by positivity) (by positivity)
    _ ≤ m^2 * k * (m*m/21) := by
      rw [sum_const,nsmul_eq_mul]
      have hc : ((shell n).card:ℝ) ≤ ((n:ℝ)+1)^2 := by exact_mod_cast card_shell n
      gcongr
      exact hc.trans (pow_le_pow_left₀ (by positivity) (by unfold m; linarith) _)
    _ = 4.4/21 * m^17 * (4/5:ℝ)^n := by unfold k; ring
    _ ≤ _ := by
      change _ ≤ 5 * m^17 * (4/5:ℝ)^n
      gcongr
      norm_num

theorem summable_reserve : Summable (reserve (4/5)) := by
  have ht := summable_pow_mul_geometric_of_norm_lt_one 17
    (by norm_num : ‖(4/5:ℝ)‖ < 1)
  have hh := ((summable_nat_add_iff 4).mpr ht).mul_left (5/(4/5:ℝ)^4)
  refine .of_nonneg_of_le (fun _ => reserve_nn (by norm_num) _) reserve_limit ?_
  refine hh.congr (fun n => ?_)
  rw [pow_add]
  push_cast
  ring

theorem in_strip (hv : v ∈ Set.Ioo (-1.1) 1.1) : q ≤ 4/5 ∧ q * |v| ≤ 4/5 := by
  have h : |v| ≤ 1.1 := (abs_lt.mpr hv).le
  exact ⟨q_simple.trans (by norm_num), (mul_le_mul q_simple h
    (abs_nonneg _) (by norm_num)).trans (by norm_num)⟩

end
end HeatKernel.FirstFoot.Witness
