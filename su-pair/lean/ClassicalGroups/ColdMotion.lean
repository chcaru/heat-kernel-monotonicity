/-
Local control of the first derivative at a point moving by c/T.
-/
import ClassicalGroups.ShortProfile

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Cold
noncomputable section

open Wronskians ShortTime EdgeJets

variable {m n p q r : ℕ} {T x y D R c A : ℝ} {s : ℂ}

def offset (m : ℕ) (c T : ℝ) := shift m (foot m-c/T)
def distanceFactor (m : ℕ) (c : ℝ) := ↑(m+1:ℕ)*c

theorem displacement (hm : 0 < m) (c T : ℝ) :
    offset m c T = foot m - distanceFactor m c / T := by
  unfold offset shift distanceFactor
  rw [mul_sub,← mul_div_assoc,sub_right_comm,← shift,shift_foot hm]

theorem near (hm : 0 < m) (c : ℝ) : Tendsto (offset m c) atTop (𝓝 (foot m)) := by
  have hd : Tendsto (fun T : ℝ => distanceFactor m c/T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  simpa only [sub_zero] using
    ((tendsto_const_nhds (x := foot m)).sub hd).congr'
      (Eventually.of_forall (fun T => (displacement hm c T).symm))

theorem local_lipschitz {f : ℝ → ℝ} (hf : AnalyticAt ℝ f x) (h0 : f x = 0) :
    ∃ L > (0:ℝ), ∀ᶠ y in 𝓝 x, y < x → |f y| ≤ L*(x-y) := by
  let L := |deriv f x|+1
  have hi : ∀ᶠ z in 𝓝 x, |deriv f z| < L :=
    hf.deriv.continuousAt.abs (gt_mem_nhds (by unfold L;linarith))
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp (hf.eventually_analyticAt.and hi)
  refine ⟨L,by unfold L;positivity,?_⟩
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  intro hl
  rw [Metric.mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr hl)] at hy
  have hb (z : ℝ) (hz : z ∈ Set.Icc y x) : dist z x < r := by
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hz.2)]
    linarith [hz.1]
  obtain ⟨u,hu,he⟩ := exists_deriv_eq_slope f hl
    (fun z hz => (hh (hb z hz)).1.continuousAt.continuousWithinAt)
    (fun z hz => (hh (hb z (Set.Ioo_subset_Icc_self hz))).1.differentiableAt.differentiableWithinAt)
  rw [eq_div_iff (sub_pos.mpr hl).ne',h0,zero_sub] at he
  rw [← abs_neg,← he,abs_mul,abs_of_pos (sub_pos.mpr hl)]
  exact mul_le_mul_of_nonneg_right (hh (hb u (Set.Ioo_subset_Icc_self hu))).2.le
    (sub_pos.mpr hl).le

def residual (p : ℕ) (x : ℝ) := deriv (basis p) x+beta p*basis p x

theorem motion (hp : 3 ≤ p+1) (hc : 0 < c) :
    ∃ L > (0:ℝ), ∀ᶠ T in atTop, |residual p (offset (p+1) c T)| ≤ L/T := by
  have hf : AnalyticAt ℝ (residual p) (foot (p+1)) := by
    have h := basis_diff p (foot_sine hp).ne'
    exact h.deriv.add (analyticAt_const.mul h)
  have h0 : residual p (foot (p+1)) = 0 := by
    rw [residual,beta,div_mul_cancel₀ _ (basis_pos hp).ne',add_neg_cancel]
  obtain ⟨L,hL,h⟩ := local_lipschitz hf h0
  have hm : 0 < p+1 := by omega
  have hd : 0 < distanceFactor (p+1) c := by unfold distanceFactor;positivity
  refine ⟨L*distanceFactor (p+1) c,by positivity,?_⟩
  filter_upwards [(near hm c).eventually h,eventually_gt_atTop (0:ℝ)] with T he ht
  refine (he (by rw [displacement hm];exact sub_lt_self _ (by positivity))).trans_eq ?_
  rw [displacement hm,sub_sub_cancel,← mul_div_assoc]
end
end HeatKernel.FirstFoot.Cold
