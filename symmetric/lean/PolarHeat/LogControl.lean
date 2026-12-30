/-
Uniform spatial Lipschitz control of the corrected logarithmic derivative.
-/
import PolarHeat.LogProfile

open Filter Metric Real
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open Geometry

variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    {G V F : ℝ → D → ℝ} {d t : ℝ} {b : ℕ} {x : D}

/-- Uniform spatial regularity of the logarithm after removing its Gaussian.
The scalar offset can depend on time. -/
structure LogControl (G : ℝ → D → ℝ) where
  H : ℝ → D → ℝ
  c : ℝ → ℝ
  r : ℝ
  B : ℝ
  radius : 0 < r
  positive : 0 < B
  data : ∀ᶠ t in 𝓝[>] (0:ℝ),
    (∀ x ∈ closedBall (0:D) r, DifferentiableAt ℝ (H t) x ∧
      ∀ᶠ y in 𝓝 x, H t y = log (G t y) + ‖y‖^2/(4*t) + c t) ∧
    ∀ x ∈ closedBall (0:D) r, ∀ y ∈ closedBall (0:D) r,
      ‖fderiv ℝ (H t) x - fderiv ℝ (H t) y‖ ≤ B * ‖x-y‖

namespace PlaneExpansion
variable (a : PlaneExpansion G b) (hb : 2 < b)

lemma log_eq (ht : 0 < t) (he : a.profile t x = G t x * a.mass * reversePulse a.d t x)
    (hp : 0 < a.profile t x) :
    a.logarithm t x = log (G t x) + ‖x‖^2/(4*t) + (log a.mass + log (t^a.d)) := by
  have hg : G t x ≠ 0 := fun hh => hp.ne' (by rw [he,hh,zero_mul,zero_mul])
  rw [logarithm,he,log_mul (mul_ne_zero hg a.positive.ne') (reversePulse_pos _ ht _).ne',
    log_mul hg a.positive.ne',reversePulse,log_mul (rpow_pos_of_pos ht _).ne'
      (exp_pos _).ne',log_exp,heatPhase_eq]
  ring

include a hb

theorem logarithmic [FiniteDimensional ℝ D] : Nonempty (LogControl G) := by
  obtain ⟨L,hl⟩ := a.log_limit hb
  have hn := (continuous_norm.tendsto L).comp hl
  have hh := ((a.initial hb).eventually (lt_mem_nhds one_pos)).and
    (hn.eventually (gt_mem_nhds (lt_add_one ‖L‖)))
  obtain ⟨S,hS,U,hU,hu⟩ := mem_prod_iff.mp hh
  obtain ⟨r,hr,hu'⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem hU a.profile_eq.eventually_nhds)
  refine ⟨a.logarithm,(fun t => log a.mass + log (t^a.d)),r,‖L‖+1,hr,by positivity,?_⟩
  filter_upwards [hS,self_mem_nhdsWithin] with s hs ht
  change 0 < s at ht
  have hm (y) (hy : y ∈ closedBall (0:D) r) := hu (a := (s,y)) ⟨hs,(hu' hy).1⟩
  have hp (y) (hy : y ∈ closedBall (0:D) r) : 0 < a.profile s y := (hm y hy).1
  have hd (y) (hy : y ∈ closedBall (0:D) r) : ContDiffAt ℝ 2 (a.logarithm s) y :=
    (a.regular ht).contDiffAt.log (hp y hy).ne'
  constructor
  · intro y hy
    refine ⟨(hd y hy).differentiableAt (by decide),?_⟩
    filter_upwards [(hu' hy).2,(a.regular ht).continuous.continuousAt.eventually
      (lt_mem_nhds (hp y hy))] with z hz hz' using a.log_eq ht (hz s ht) hz'
  intro y hy z hz
  exact (convex_closedBall (0:D) r).norm_image_sub_le_of_norm_fderiv_le
    (fun w hw => ((hd w hw).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    (fun w hw => (hm w hw).2.le) hz hy

end PlaneExpansion
end
end PolarHeat.Riemann
