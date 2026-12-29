/-
Gaussian moments on an arbitrary discrete subgroup. The subgroup
can have any rank in its finite-dimensional ambient space.
-/
import PolarHeat.Discrete
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable (L : Submodule ℤ V) [DiscreteTopology L]

lemma escape (x : V) : Tendsto (fun z : L => ‖x - (z : V)‖) cofinite atTop := by
  apply tendsto_atTop.mpr
  intro b
  rw [eventually_cofinite]
  refine ((finite_period_ball L x b).preimage (Subtype.val_injective.injOn (s := _))).subset ?_
  intro z hz
  refine ⟨?_, z.2⟩
  rw [Metric.mem_closedBall, dist_eq_norm']
  exact (not_le.mp hz).le

lemma finite_rate {s : ℝ} (hs : 0 < s) (x : V) (R : ℝ) :
    {z : L | s * ‖x - (z : V)‖ ^ 2 ≤ R}.Finite := by
  have h := (escape L x).eventually (eventually_gt_atTop (max 1 (R / s)))
  refine (eventually_cofinite.mp h).subset ?_
  intro z hz h'
  change s * ‖x - (z : V)‖ ^ 2 ≤ R at hz
  obtain ⟨h1, h2⟩ := max_lt_iff.mp h'
  have hl := (div_lt_iff₀' hs).mp h2
  exact (lt_irrefl R) ((hl.trans_le (mul_le_mul_of_nonneg_left (by nlinarith : ‖x - (z : V)‖ ≤
    ‖x - (z : V)‖ ^ 2) hs.le)).trans_le hz)

private lemma gaussian_decay (k : ℕ) (p : ℝ) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ t in atTop, t ^ k * exp (-s * t ^ 2) ≤ t ^ p := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((k : ℝ) - p) s hs).eventually
    (gt_mem_nhds zero_lt_one)
  filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with t ht h1
  have hp : 0 < t := zero_lt_one.trans h1
  have e : t ^ k * exp (-s * t ^ 2) = t ^ p * (t ^ ((k : ℝ) - p) * exp (-s * t ^ 2)) := by
    rw [← mul_assoc, ← Real.rpow_add hp, add_sub_cancel, Real.rpow_natCast]
  rw [e]
  apply mul_le_of_le_one_right (Real.rpow_nonneg hp.le _)
  exact le_trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by nlinarith : t ≤ t ^ 2) (by linarith : -s ≤ 0)))
    (Real.rpow_nonneg hp.le _)) (le_of_lt ht)

lemma moments (x : V) (k : ℕ) {s : ℝ} (hs : 0 < s) :
    Summable (fun z : L => ‖x - (z : V)‖ ^ k * exp (-s * ‖x - (z : V)‖ ^ 2)) := by
  let p : ℝ := -(Module.finrank ℤ L : ℝ) - 1
  refine Summable.of_norm_bounded_eventually (ZLattice.summable_norm_sub_rpow L p
    (by unfold p; linarith) x) ?_
  filter_upwards [(escape L x).eventually (gaussian_decay k p hs)] with z hz
  rw [Real.norm_of_nonneg (by positivity), norm_sub_rev (z : V) x]
  exact hz

lemma gaussian_sum (x : V) {s : ℝ} (hs : 0 < s) :
    Summable (fun z : L => exp (-s * ‖x - (z : V)‖ ^ 2)) := by
  simpa using moments L x 0 hs
end
end PolarHeat
