/-
Each row of the six-row table consists of a positive linear combination
of frequencies through 22. Certify the floors at s = 1 and a global
upper bound for the third derivative using only rational endpoints.
-/
import SU4.Rates
import SU4.Collect

open Real Finset Filter
open scoped Topology Matrix.Norms.L2Operator

namespace HeatKernel.FirstFoot.Witness
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling
open Turns Weyl MatrixHeat CommonRay


abbrev Block := (ℕ → ℝ) → ℝ

structure Laws (B : Block) : Prop where
  mono : ∀ {f g : ℕ → ℝ}, (∀ k, k ≤ 22 → f k ≤ g k) → B f ≤ B g
  diff : ∀ {f : ℝ → ℕ → ℝ} {g : ℕ → ℝ} {s : ℝ},
    (∀ k, HasDerivAt (fun x => f x k) (g k) s) → HasDerivAt (fun x => B (f x)) (B g) s
  neg : ∀ f, B (fun k => -f k) = -B f

structure Row (B : Block) (p : ℕ) (a b d : ℝ) : Prop where
  laws : Laws B
  r : a/10^6 < q^p * B (rate 1) ∧ q^p * B (rate 1) < (a+1)/10^6
  c : b/10^6 < q^p * B (accel 1) ∧ q^p * B (accel 1) < (b+1)/10^6
  j : ∀ s, |q^p * B (jerk s)| < d/1000

def check (p : ℕ) (l u a : ℝ) : Prop :=
  a/10^6 < 0.6872892787^p*l ∧ a/10^6 < 0.6872892788^p*l ∧
  0.6872892787^p*u < (a+1)/10^6 ∧ 0.6872892788^p*u < (a+1)/10^6

lemma weigh {p : ℕ} {x l u a : ℝ} (h : check p l u a) (hl : l ≤ x) (hr : x ≤ u) :
    a/10^6 < q^p * x ∧ q^p * x < (a+1)/10^6 := by
  have ha := pow_le_pow_left₀ (by norm_num) q_bounds.1.le p
  have hb := pow_le_pow_left₀ q_pos.le q_bounds.2.le p
  have hm := pow_nonneg q_pos.le p
  constructor
  · refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hl hm)
    rcases le_total 0 l with hs|hs
    · exact h.1.trans_le (mul_le_mul_of_nonneg_right ha hs)
    · exact h.2.1.trans_le (mul_le_mul_of_nonpos_right hb hs)
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hr hm) ?_
    rcases le_total 0 u with hs|hs
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hb hs) h.2.2.2
    · exact lt_of_le_of_lt (mul_le_mul_of_nonpos_right ha hs) h.2.2.1

theorem certify {B : Block} {p : ℕ} {a b d : ℝ} (h : Laws B)
    (h₁ : check p (B fun k => wRate k - 0.0000001) (B fun k => wRate k + 0.0000001) a)
    (h₂ : check p (B fun k => wAccel k - 0.000001) (B fun k => wAccel k + 0.000001) b)
    (h₃ : 0.6872892788^p * B wJerk < d/1000) : Row B p a b d := by
  refine ⟨h,weigh h₁ ?_ ?_,weigh h₂ ?_ ?_,fun s => ?_⟩
  · exact h.mono fun _ hk => by linarith [(abs_le.mp (e_rate hk)).1]
  · exact h.mono fun _ hk => by linarith [(abs_le.mp (e_rate hk)).2]
  · exact h.mono fun _ hk => by linarith [(abs_le.mp (e_accel hk)).1]
  · exact h.mono fun _ hk => by linarith [(abs_le.mp (e_accel hk)).2]
  · have hw : |B (jerk s)| ≤ B wJerk := by
      rw [abs_le']
      exact ⟨h.mono (fun _ hk => (abs_le'.mp (e_jerk s hk)).1),
        by rw [← h.neg]; exact h.mono (fun _ hk => (abs_le'.mp (e_jerk s hk)).2)⟩
    rw [abs_mul,abs_of_nonneg (pow_nonneg q_pos.le p)]
    exact lt_of_le_of_lt (mul_le_mul (pow_le_pow_left₀ q_pos.le q_bounds.2.le _)
      hw (abs_nonneg _) (by positivity)) h₃

end
end HeatKernel.FirstFoot.Witness
