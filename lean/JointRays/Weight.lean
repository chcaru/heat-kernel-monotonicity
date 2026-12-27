/-
The weight equals the first spectral exponential at infinity and
an off-diagonal Gaussian at zero. Its integral normalizes the
derivative bound without any finiteness assumption on total mass.
-/
import FootCurvature

open Filter Real MeasureTheory
open scoped Topology Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.JointRays
noncomputable section

open Turns (Mat SU)
open Weyl (density)
open MatrixHeat (heat heat_pos)
open MetricHeat CommonRay SmallRanks

variable {n d : ℕ} {ν μ : Measure ℝ} {a b t C : ℝ}

def mass (n : ℕ) (b : ℝ) (ν : Measure ℝ) := ∫ t, envelope n b t ∂ν

def late (n : ℕ) (b a : ℝ) (ν : Measure ℝ) :=
  ∫ t, (Set.Ici a).indicator (envelope n b) t ∂ν

def Balance (n : ℕ) (b a C : ℝ) (ν : Measure ℝ) : Prop :=
  mass n b ν ≤ C * late n b a ν

theorem mass_pos (hν : Admissible n ν) (hb : 0 < b) :
    0 < mass n b ν := by
  have hh := negative_mean hν.nonzero (hν.moment b hb).neg
    (ae_of_all _ fun t => neg_neg_of_pos (envelope_pos n b t))
  simpa only [Pi.neg_apply,integral_neg,neg_lt_zero,mass] using hh

theorem late_int (hν : Admissible n ν) (hb : 0 < b) (a : ℝ) :
    Integrable ((Set.Ici a).indicator (envelope n b)) ν :=
  (hν.moment b hb).indicator measurableSet_Ici

theorem envelope_order (n : ℕ) {c : ℝ} (hbc : b ≤ c) (ht : 0 < t) :
    envelope n c t ≤ envelope n b t := by
  unfold envelope
  split
  · exact le_rfl
  exact exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hbc) ht.le)

theorem envelope_at_most (hn : 2 ≤ n) (hb : 0 < b) (ht : 0 < t) :
    exp (-CommonRay.gap n) * envelope n b t ≤ fast n t := by
  unfold envelope
  split
  · exact mul_le_of_le_one_left (exp_pos _).le
      (exp_le_one_iff.mpr (neg_nonpos.mpr (gap_pos hn).le))
  rename_i ht'
  rw [damp,fast,← exp_add,exp_le_exp]
  exact (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le)
    ht.le)).trans (by nlinarith [gap_pos hn])

theorem eventually_balanced (hν : Admissible n ν) (hb : 0 < b) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), Balance n b a 2 ν := by
  have hs : Tendsto (fun a => late n b a ν) (𝓝[>] (0:ℝ)) (𝓝 (mass n b ν)) := by
    apply tendsto_integral_filter_of_dominated_convergence (envelope n b)
      (Eventually.of_forall fun a => (late_int hν hb a).aestronglyMeasurable) _
      (hν.moment b hb)
    · filter_upwards [hν.support] with t ht
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT ht] with a ha
      exact (Set.indicator_of_mem (Set.mem_Ici.mpr ha.2.le) _).symm
    exact Eventually.of_forall fun a => ae_of_all _ fun t => by
      rw [Real.norm_eq_abs,Set.indicator]
      split
      · exact (abs_of_pos (envelope_pos n b t)).le
      rw [abs_zero]
      exact (envelope_pos n b t).le
  filter_upwards [hs.eventually (lt_mem_nhds (half_lt_self (mass_pos hν hb)))] with a ha
  unfold Balance
  linarith

end
end HeatKernel.FirstFoot.JointRays
