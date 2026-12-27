/-
Rational enclosures for the sine and cosine at multiples of π / 8.
The induction step rotates by a quarter turn.
-/
import SU4.Cost

open Real Finset Filter
open scoped Topology Matrix.Norms.L2Operator

namespace HeatKernel.FirstFoot.Witness
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling
open Turns Weyl MatrixHeat CommonRay


def sine : ℕ → ℝ
  | 0 => 0
  | 1 => 0.38268343
  | 2 => 0.70710678
  | 3 => 0.92387953
  | 4 => 1
  | 5 => 0.92387953
  | 6 => 0.70710678
  | 7 => 0.38268343
  | k + 8 => -sine k

lemma rad2 : 1.414213562 ≤ √2 ∧ √2 ≤ 1.414213563 := by
  rw [Real.le_sqrt (by norm_num) (by norm_num),Real.sqrt_le_iff]
  norm_num

lemma oct_s : |Real.sin (π/8) - 0.38268343| ≤ 0.00000001 := by
  rw [Real.sin_pi_div_eight,abs_le]
  have a : 0.76536684 ≤ √(2 - √2) := by
    apply (Real.le_sqrt (by norm_num) (by linarith [rad2.2])).mpr
    linarith [rad2.2]
  have b : √(2 - √2) ≤ 0.76536688 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by norm_num, by linarith [rad2.1]⟩
  constructor <;> linarith

lemma oct_c : |Real.cos (π/8) - 0.92387953| ≤ 0.00000001 := by
  rw [Real.cos_pi_div_eight,abs_le]
  have a : 1.84775904 ≤ √(2 + √2) := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    linarith [rad2.1]
  have b : √(2 + √2) ≤ 1.84775908 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by norm_num, by linarith [rad2.2]⟩
  constructor <;> linarith

theorem oct (k : ℕ) :
    |Real.sin (freqR k) - sine k| ≤ 0.00000001 ∧
    |Real.cos (freqR k) - sine (k+4)| ≤ 0.00000001 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => norm_num [freqR,sine]
    | 1 =>
      rw [show freqR 1 = π/8 by norm_num [freqR]]
      exact ⟨oct_s,oct_c⟩
    | 2 =>
      rw [show freqR 2 = π/4 by norm_num [freqR]; ring, Real.sin_pi_div_four,
        Real.cos_pi_div_four]
      have d : |√2/2 - 0.70710678| ≤ 0.00000001 := by
        rw [abs_le]
        constructor <;> linarith [rad2.1,rad2.2]
      exact ⟨d,d⟩
    | 3 =>
      rw [show freqR 3 = π/2 - π/8 by norm_num [freqR]; ring,Real.sin_pi_div_two_sub,
        Real.cos_pi_div_two_sub]
      exact ⟨oct_c,oct_s⟩
    | k+4 =>
      obtain ⟨a,b⟩ := ih k (by omega)
      rw [show freqR (k+4) = freqR k + π/2 by unfold freqR; push_cast; ring,
        Real.sin_add_pi_div_two,Real.cos_add_pi_div_two]
      refine ⟨b,?_⟩
      change |-Real.sin (freqR k) - -sine k| ≤ _
      rwa [neg_sub_neg,abs_sub_comm]

end
end HeatKernel.FirstFoot.Witness
