/-
A common complex neighborhood of the perpendicular foot for fixed degree.
-/
import ClassicalGroups.NumeratorError

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Cold
noncomputable section

open Wronskians ShortTime EdgeJets

variable {m n p q r : ℕ} {T x y D R c A : ℝ} {s : ℂ}

def foot (m : ℕ) := 1/(m:ℝ)
def correction (p : ℕ) (T : ℝ) (s : ℂ) :=
  small p T s / Complex.sin (π*s)^(p+1)
def remainderR (p : ℕ) (T D : ℝ) := (correction p T D).re

theorem foot_range (hm : 3 ≤ m) : 0 < foot m ∧ foot m < 2/5 := by
  have hi : (3:ℝ) ≤ m := by exact_mod_cast hm
  rw [foot]
  exact ⟨by positivity,(div_lt_iff₀ (by positivity)).mpr (by linarith)⟩

theorem foot_sine (hm : 3 ≤ m) : 0 < sin (π*foot m) := by
  obtain ⟨hl,hu⟩ := foot_range hm
  exact sin_pos_of_pos_of_lt_pi (by positivity) (mul_lt_of_lt_one_right pi_pos (by linarith))

structure Disk (m : ℕ) (R c : ℝ) : Prop where
  radius : 0 < R
  floor : 0 < c
  upper : ∀ s ∈ Metric.ball (foot m:ℂ) R, ‖s‖ < 2/5
  lower : ∀ s ∈ Metric.ball (foot m:ℂ) R, 1 ≤ 2*(m:ℝ)*s.re
  sine : ∀ s ∈ Metric.ball (foot m:ℂ) R, c ≤ ‖Complex.sin (π*s)‖

theorem disk_exists (hm : 3 ≤ m) : ∃ R c, Disk m R c := by
  let c := sin (π*foot m)/2
  have hh := foot_sine hm
  have hp : 0 < c := by unfold c;linarith
  have hu : ∀ᶠ s : ℂ in 𝓝 (foot m:ℂ), ‖s‖ < 2/5 :=
    continuous_norm.continuousAt (gt_mem_nhds (by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (foot_range hm).1]
      exact (foot_range hm).2))
  have hl : ∀ᶠ s : ℂ in 𝓝 (foot m:ℂ), 1 < 2*(m:ℝ)*s.re :=
    (show ContinuousAt (fun s : ℂ => 2*(m:ℝ)*s.re) (foot m:ℂ) by fun_prop)
      (lt_mem_nhds (by
        have : 0 < m := by omega
        dsimp only
        rw [Complex.ofReal_re,foot];field_simp;linarith))
  have hs : ∀ᶠ s : ℂ in 𝓝 (foot m:ℂ), c < ‖Complex.sin (π*s)‖ :=
    (show ContinuousAt (fun s : ℂ => ‖Complex.sin (π*s)‖) (foot m:ℂ) by fun_prop)
      (lt_mem_nhds (by
        dsimp only
        rw [← Complex.ofReal_mul,← Complex.ofReal_sin,Complex.norm_real,
          Real.norm_eq_abs,abs_of_pos hh]
        unfold c;linarith))
  obtain ⟨R,hR,h⟩ := Metric.eventually_nhds_iff.mp (hu.and (hl.and hs))
  exact ⟨R,c,hR,hp,fun _ hi => (h hi).1,fun _ hi => (h hi).2.1.le,fun _ hi => (h hi).2.2.le⟩


theorem correction_bound (d : Disk (p+1) R c) (W : Window (p+1+1) (T/2)) :
    AnalyticBound (correction p T) (foot (p+1)) R
      (p.factorial*stripCost p/c^(p+1)/T) := by
  have hc := d.floor
  have hh : 0 < T := by linarith [W.pos]
  have h (s : ℂ) (hs : s ∈ Metric.ball (foot (p+1):ℂ) R) :
      Complex.sin (π*s) ≠ 0 := norm_pos_iff.mp (hc.trans_le (d.sine s hs))
  constructor
  · refine DifferentiableOn.div ((small_diff W).mono ?_) (by fun_prop) ?_
    · exact fun x hx => by simpa using d.upper x hx
    exact fun x hx => pow_ne_zero _ (h x hx)
  intro s hs
  rw [correction,norm_div,norm_pow,div_right_comm _ (c^_)]
  exact div_le_div₀ (by have := stripCost_pos p; positivity)
    (small_bound W (d.upper _ hs) (d.lower _ hs)) (by positivity) (pow_le_pow_left₀ hc.le (d.sine _ hs) _)
end
end HeatKernel.FirstFoot.Cold
