/-
A mixed endpoint bound by two mean values, requiring no derivative estimate at the singular endpoint.
-/
import PolarHeat.BackwardBound

open Filter Real Set
open scoped Topology ContDiff

namespace PolarHeat.Stratum
noncomputable section

open Riemann

variable {a b c u s t C M L T : ℝ} {f g p q : ℝ → ℝ}

variable {I J : ℝ → ℝ → ℝ}

lemma move_parameter (ht : 0 < T)
    (hp : ∀ᶠ x in 𝓝 s, ContinuousOn (fun u => I u x) (Icc 0 T) ∧
      ∀ u ∈ Ioo 0 T, HasDerivAt (fun v => I v x) (J u x) u ∧
        DifferentiableAt ℝ (J u) x ∧ |deriv (J u) x| ≤ L)
    (h₀ : DifferentiableAt ℝ (I 0) s) (hT : DifferentiableAt ℝ (I T) s) :
    |deriv (I T) s - deriv (I 0) s| ≤ L * T := by
  obtain ⟨a₀,ha,hb⟩ := Metric.mem_nhds_iff.mp hp
  have he := hp.self_of_nhds
  have hd := hT.hasDerivAt.sub h₀.hasDerivAt
  refine le_of_tendsto hd.tendsto_slope.abs ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds s ha)] with x hn hx
  have hn' : x ≠ s := hn
  have k := hb hx
  have hj : ∀ u ∈ Ioo 0 T, |J u x - J u s| ≤ L * |x-s| := by
    intro u hu
    have H (a b : ℝ) (h : a ≤ b) (hc : Icc a b ⊆ Metric.ball s a₀) :
        |J u b - J u a| ≤ L * (b-a) := by
      refine slope_bound (g := deriv (J u)) h (fun z hz =>
        ((hb (hc hz)).2 u hu).2.1.continuousAt.continuousWithinAt)
        (fun z hz => ((hb (hc (Ioo_subset_Icc_self hz))).2 u hu).2.1.hasDerivAt)
        (fun z hz => ((hb (hc (Ioo_subset_Icc_self hz))).2 u hu).2.2)
    rcases le_total s x with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact H _ _ h ((convex_ball s a₀).ordConnected.out (Metric.mem_ball_self ha) hx)
    rw [abs_sub_comm,abs_sub_comm x s,abs_of_nonneg (sub_nonneg.mpr h)]
    exact H _ _ h ((convex_ball s a₀).ordConnected.out hx (Metric.mem_ball_self ha))
  have hh := slope_bound ht.le (k.1.sub he.1)
    (fun u hu => (k.2 u hu).1.sub (he.2 u hu).1) hj
  rw [slope_def_field,abs_div,div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hn'))]
  simp only [Pi.sub_apply,sub_zero] at *
  rwa [sub_sub_sub_comm,mul_right_comm]
end
end PolarHeat.Stratum
