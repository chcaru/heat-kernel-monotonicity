/-
Termwise differentiation in space for every positive integral power.
The same majorant works on any bounded interval.
-/
import FirstFoot.CirclePulse
import Mathlib.Analysis.Calculus.SmoothSeries

open Real Set Filter
open scoped Topology

namespace HeatKernel.FirstFoot.Circle
noncomputable section

def powers (T : ℝ) (p : ℕ) := wrapped T (fun x => pulse x ^ p)
def velocity (T : ℝ) (p : ℕ) := wrapped T (speed p)

variable {T : ℝ} {p : ℕ}

theorem shift_bound {R x : ℝ} (hx : x ∈ Ioo (-R) R) (v : ℝ) :
    pulse (x+v) ≤ 2*cosh R*pulse v := by
  have hc : cosh x ≤ cosh R := cosh_le_cosh.mpr
    ((abs_le.mpr ⟨hx.1.le,hx.2.le⟩).trans (le_abs_self _))
  have hu : cosh v ≤ 2*cosh (x+v)*cosh x := by
    have he : cosh (x+v+x) + cosh v = 2*cosh (x+v)*cosh x := by
      have hd := cosh_sub (x+v) x
      rw [show x+v-x = v by ring] at hd
      rw [cosh_add (x+v),hd]
      ring
    linarith only [he,cosh_pos (x+v+x)]
  rw [pulse,pulse,k,k]
  field_simp
  linarith only [hu, mul_le_mul_of_nonneg_left hc (cosh_pos (x+v)).le,one_le_cosh R]

theorem sum_pulse (ht : 0 < T) (x : ℝ) :
    HasSum (fun j : ℤ => pulse (x+j*(2*T))) (2*K T 1 x) := (at_one.sum ht x).mul_left 2

theorem sum_powers (ht : 0 < T) (hp : 1 ≤ p) (x : ℝ) :
    HasSum (fun j : ℤ => pulse (x+j*(2*T)) ^ p) (powers T p x) :=
  (Summable.of_nonneg_of_le (fun _ => (pow_pos (pulse_pos _) _).le)
    (fun _ => pulse_pow_le hp _) (sum_pulse ht x).summable).hasSum

theorem sum_speed (ht : 0 < T) (hp : 1 ≤ p) (x : ℝ) :
    Summable fun j : ℤ => speed p (x+j*(2*T)) :=
  Summable.of_norm_bounded ((sum_pulse ht x).summable.mul_left (p:ℝ))
    (fun _ => speed_bound hp _)

private theorem wrapped_deriv (ht : 0 < T) {f g : ℝ → ℝ} (x : ℝ)
    (hf : ∀ y, HasDerivAt f (g y) y)
    (hs : Summable fun j : ℤ => f (x+j*(2*T)))
    {C : ℝ} (hC : 0 ≤ C) (hg : ∀ y, ‖g y‖ ≤ C*pulse y) :
    HasDerivAt (wrapped T f) (wrapped T g x) x := by
  let R := |x|+1
  have hx : x ∈ Ioo (-R) R := by
    unfold R
    exact ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun (j : ℤ) y => f (y+j*(2*T))) (g' := fun j y => g (y+j*(2*T)))
    ((sum_pulse ht 0).summable.mul_left (C*(2*cosh R))) isOpen_Ioo isPreconnected_Ioo
    ?_ ?_ hx hs hx
  · intro j y _
    have hd := (hf (y+j*(2*T))).comp y ((hasDerivAt_id' y).add_const (j*(2*T)))
    rw [mul_one] at hd
    exact hd
  · intro j y hy
    rw [zero_add,mul_assoc]
    exact (hg _).trans (mul_le_mul_of_nonneg_left (shift_bound hy _) hC)

theorem powers_d (ht : 0 < T) (hp : 1 ≤ p) (x : ℝ) :
    HasDerivAt (powers T p) (velocity T p x) x :=
  wrapped_deriv ht x (pulse_pow p) (sum_powers ht hp x).summable (Nat.cast_nonneg _)
    (speed_bound hp)

theorem powers_dd (ht : 0 < T) (hp : 1 ≤ p) (x : ℝ) :
    HasDerivAt (velocity T p) (nextOp p (powers T p x) (powers T (p+1) x)) x := by
  have hd := wrapped_deriv ht x (speed_deriv p) (sum_speed ht hp x) (by positivity)
    (accel_bound hp)
  have he : HasSum (fun j : ℤ => nextOp p (pulse (x+j*(2*T)) ^ p)
      (pulse (x+j*(2*T)) ^ (p+1))) (nextOp p (powers T p x) (powers T (p+1) x)) :=
    ((sum_powers ht hp x).mul_left ((p:ℝ)^2)).sub
      ((sum_powers ht (show 1 ≤ p+1 by omega) x).mul_left ((p:ℝ)*(p+1/2:ℝ)))
  rw [← he.tsum_eq]
  exact hd

theorem powers_even (T : ℝ) (p : ℕ) (x : ℝ) : powers T p (-x) = powers T p x := by
  unfold powers wrapped
  rw [← (Equiv.neg ℤ).tsum_eq (fun j : ℤ => pulse (-x+j*(2*T)) ^ p)]
  refine tsum_congr fun j => ?_
  change pulse (-x+↑(-j)*(2*T)) ^ p = _
  rw [Int.cast_neg, show -x + -(j:ℝ)*(2*T) = -(x+j*(2*T)) by ring,pulse,k_neg]
  rfl

theorem powers_reflect (T : ℝ) (p : ℕ) (x : ℝ) : powers T p (2*T-x) = powers T p x := by
  rw [show 2*T-x = -x+2*T by ring, ← powers_even T p x]
  exact wrapped_shift _ T (-x)

theorem powers_chain (ht : 0 < T) : Chain T (powers T) (velocity T) :=
  ⟨powers_even T,powers_reflect T,fun _ hp => powers_d ht hp, fun _ hp => powers_dd ht hp⟩

end
end HeatKernel.FirstFoot.Circle
