/-
Periodized Gaussian. The inverse width s is 1/(4t) at heat time t.
The normalizing factor depends only on the lattice and the time.
-/
import PolarHeat.Moments
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.Dual

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

def bell (s : ℝ) (x : V) : ℝ := exp (-s * ‖x‖ ^ 2)

def theta (L : Submodule ℤ V) (s : ℝ) (x : V) : ℝ := ∑' z : L, bell s (x - z)

variable (L : Submodule ℤ V) [DiscreteTopology L] {s : ℝ}

lemma theta_positive (hs : 0 < s) (x : V) : 0 < theta L s x :=
  (gaussian_sum L x hs).tsum_pos (fun _ => (exp_pos _).le) 0 (exp_pos _)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [DiscreteTopology L] in
lemma theta_period (s : ℝ) (x : V) (z : L) : theta L s (x + z) = theta L s x := by
  unfold theta
  rw [← (Equiv.addRight z).tsum_eq (fun y : L => bell s (x + z - y))]
  simp

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [DiscreteTopology L] in
lemma theta_period_sub (s : ℝ) (x : V) {z : V} (hz : z ∈ L) :
    theta L s (x - z) = theta L s x := by
  simpa [sub_eq_add_neg] using theta_period L s x (-⟨z, hz⟩)

def envelope (s R : ℝ) (z : V) : ℝ := exp (s * R ^ 2) * bell (s / 2) z

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
lemma bell_le {R : ℝ} (hs : 0 < s) {x : V} (hx : ‖x‖ ≤ R) (z : V) :
    bell s (x - z) ≤ envelope s R z := by
  unfold envelope bell
  rw [← exp_add, exp_le_exp]
  have hle : ‖z‖ ≤ R + ‖x - z‖ := by
    exact (norm_le_norm_add_norm_sub x z).trans (by linarith)
  have h2 : ‖z‖ ^ 2 ≤ 2 * (R ^ 2 + ‖x - z‖ ^ 2) := by
    nlinarith [sq_nonneg (R - ‖x - z‖), norm_nonneg z]
  nlinarith [mul_le_mul_of_nonneg_left h2 hs.le]

lemma envelope_sum (hs : 0 < s) (R : ℝ) :
    Summable fun z : L => envelope s R (z : V) := by
  simpa [envelope, bell] using (gaussian_sum L 0 (half_pos hs)).mul_left (exp (s * R ^ 2))

def dbell (s : ℝ) (z x : V) : StrongDual ℝ V :=
  (-2 * s * bell s (x - z)) • InnerProductSpace.toDual ℝ V (x - z)

lemma bell_deriv (s : ℝ) (z x : V) :
    HasFDerivAt (fun y => bell s (y - z)) (dbell s z x) x := by
  convert (((hasFDerivAt_id (𝕜 := ℝ) x).sub_const z).norm_sq.const_mul (-s)).exp using 1
  · rfl
  ext v
  simp [dbell, bell, InnerProductSpace.toDual_apply_apply]
  ring

lemma dbell_le {R : ℝ} (hs : 0 < s) {x : V} (hx : ‖x‖ ≤ R) (z : V) :
    ‖dbell s z x‖ ≤ (2 * s * envelope s R z) * (R + ‖z‖) := by
  rw [dbell, norm_smul, LinearIsometryEquiv.norm_map]
  simp only [norm_mul, norm_neg, Real.norm_of_nonneg (show 0 ≤ bell s (x - z) from (exp_pos _).le),
    Real.norm_of_nonneg hs.le, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (bell_le hs hx z) (by positivity))
    ((norm_sub_le ..).trans (add_le_add_left hx _)) (norm_nonneg _) (by unfold envelope bell; positivity)

lemma denvelope_sum (hs : 0 < s) (R : ℝ) :
    Summable fun z : L => (2 * s * envelope s R (z : V)) * (R + ‖(z : V)‖) := by
  have he := ((envelope_sum L hs R).mul_left (2 * s)).mul_right R
  have hf := (moments L 0 1 (half_pos hs)).mul_left (2 * s * exp (s * R ^ 2))
  refine (he.add hf).congr fun z => ?_
  simp only [envelope, bell, zero_sub, norm_neg, pow_one]
  ring

def dtheta (L : Submodule ℤ V) (s : ℝ) (x : V) : StrongDual ℝ V :=
  ∑' z : L, dbell s (z : V) x

lemma dbell_summable (hs : 0 < s) (x : V) : Summable (fun z : L => dbell s (z : V) x) :=
  Summable.of_norm_bounded (denvelope_sum L hs ‖x‖) fun z => dbell_le hs (x := x) le_rfl (z : V)

lemma theta_deriv (hs : 0 < s) (x : V) :
    HasFDerivAt (theta L s) (dtheta L s x) x := by
  have hx : x ∈ Metric.ball 0 (‖x‖ + 1) := by simp
  exact hasFDerivAt_tsum_of_isPreconnected (f := fun z : L => fun y : V => bell s (y - z))
    (f' := fun z : L => dbell s (z : V)) (denvelope_sum L hs (‖x‖ + 1))
    Metric.isOpen_ball (convex_ball (0 : V) _).isPreconnected
    (fun z y _ => bell_deriv s (z : V) y)
    (fun z y hy => dbell_le hs (x := y) (R := ‖x‖ + 1) (le_of_lt (by simpa using hy)) (z : V)) hx (gaussian_sum L x hs) hx

lemma theta_continuous (hs : 0 < s) : Continuous (theta L s) :=
  continuous_iff_continuousAt.mpr fun x => (theta_deriv L hs x).continuousAt

lemma dtheta_continuous (hs : 0 < s) : Continuous (dtheta L s) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hc : ContinuousOn (dtheta L s) (Metric.ball 0 (‖x‖ + 1)) := by
    refine continuousOn_tsum (f := fun z : L => dbell s (z : V)) (fun z => ?_) (denvelope_sum L hs (‖x‖ + 1))
      (fun z y hy => dbell_le hs (x := y) (R := ‖x‖ + 1) (le_of_lt (by simpa using hy)) (z : V))
    exact ((continuous_const.mul (continuous_iff_continuousAt.mpr fun y =>
      (bell_deriv s (z : V) y).continuousAt)).smul
      ((InnerProductSpace.toDual ℝ V).continuous.comp (continuous_id.sub continuous_const))).continuousOn
  exact hc.continuousAt (Metric.isOpen_ball.mem_nhds (by simp))

lemma dtheta_apply (hs : 0 < s) (x v : V) :
    dtheta L s x v = -2 * s * ∑' z : L, ⟪x - (z : V), v⟫ * bell s (x - z) := by
  have e := (ContinuousLinearMap.apply ℝ ℝ v).map_tsum (dbell_summable L hs x)
  refine e.trans ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun z => ?_
  simp [dbell, InnerProductSpace.toDual_apply_apply, inner_sub_left]
  ring
end
end PolarHeat
