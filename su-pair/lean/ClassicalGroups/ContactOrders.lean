/-
Comparing jets at a one-sided contact of smooth real functions.
-/
import ClassicalGroups.LogBounds

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


def J (k : ℕ) (f : ℝ → ℝ) := iteratedDeriv k f 0

variable {f g : ℝ → ℝ}

theorem ds (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
  (contDiff_infty_iff_deriv.mp hf).2

theorem forward (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (he : f 0 = g 0)
    (hd : ∀ᶠ x in 𝓝[>] (0:ℝ), deriv f x < deriv g x) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), f x < g x := by
  obtain ⟨r,hr,ha⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hd)
  filter_upwards [Ioo_mem_nhdsGT hr] with x hx
  have hm : StrictMonoOn (g-f) (Set.Icc 0 x) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (hg.continuous.sub hf.continuous).continuousOn ?_
    rw [interior_Icc]
    intro y hy
    rw [deriv_sub (hg.differentiable (by simp) y) (hf.differentiable (by simp) y)]
    exact sub_pos.mpr (ha (by rw [dist_zero_right,Real.norm_eq_abs,abs_of_pos hy.1]
                              exact hy.2.trans hx.2) hy.1)
  have h := hm (Set.left_mem_Icc.mpr hx.1.le) (Set.right_mem_Icc.mpr hx.1.le) hx.1
  simpa only [Pi.sub_apply,he,sub_self,sub_pos] using h

theorem odd_zero (k : ℕ) (hk : Odd k) (h : ∀ x, f (-x) = f x) : J k f = 0 := by
  have he := iteratedDeriv_comp_neg k f 0
  rw [show (fun x => f (-x)) = f from funext h,neg_zero,smul_eq_mul,hk.neg_one_pow] at he
  unfold J; linarith

theorem transfer (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (k : ℕ)
    (he : ∀ i < k, J i f = J i g) (hd : J k f < J k g) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), f x < g x := by
  induction k generalizing f g with
  | zero =>
    simp only [J,iteratedDeriv_zero] at hd
    exact Eventually.filter_mono nhdsWithin_le_nhds
      (hf.continuous.continuousAt.eventually_lt hg.continuous.continuousAt hd)
  | succ k ih =>
    apply forward hf hg (by simpa [J] using he 0 (by omega))
    apply ih (ds hf) (ds hg)
    · intro i hi
      simpa only [J,iteratedDeriv_succ'] using he (i+1) (by omega)
    · simpa only [J,iteratedDeriv_succ'] using hd

theorem compare (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (k : ℕ)
    (he : ∀ i < k, J i f = J i g) (hd : ∀ᶠ x in 𝓝 (0:ℝ), f x ≤ g x) :
    J k f ≤ J k g := by
  by_contra! h
  obtain ⟨x,hl,hu⟩ := ((transfer hg hf k (fun i hi => (he i hi).symm) h).and
    (Eventually.filter_mono nhdsWithin_le_nhds hd)).exists
  exact hl.not_ge hu
end
end HeatKernel.FirstFoot.Ensemble
