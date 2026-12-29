/-
The normalized chord from the heat kernel recovers squared distance to small relative error.
-/
import PolarHeat.HeatChord
import PolarHeat.LocalMass

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open MeasureTheory Metric
variable {X : Type} [MetricSpace X] {K : ℝ → X → X → ℝ}
    {a b x y : X} {r t s h B D : ℝ}


namespace Walk

private lemma chord_exp {z u : ℝ} (ht : 0 < t) (hu : 0 ≤ u) (hs : u ≤ t)
    (h₁ : t ≤ 1) (hB : B*t ≤ 1/4)
    (hz : |z + u^2/(4*t)| ≤ B*u^2) :
    |4*t*(1-exp z)-u^2| ≤ (1+4*B)*t*u^2 := by
  have hp : 0 ≤ u^2/(4*t) := by positivity
  have he := abs_le.mp hz
  have hb : B*u^2 ≤ u^2/(4*t) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hB (sq_nonneg u)]
  have hm : |z| ≤ u^2/(2*t) := by
    rw [show u^2/(2*t) = 2*(u^2/(4*t)) by field_simp;ring]
    rw [abs_le]
    constructor <;> linarith
  have hi : |z| ≤ 1 := hm.trans (by
    rw [div_le_iff₀ (by positivity)]
    nlinarith)
  have hq : z^2 ≤ u^2/4 := by
    have he' : |z| ≤ u/2 := hm.trans (by
      rw [div_le_iff₀ (by positivity)]
      nlinarith)
    nlinarith [pow_le_pow_left₀ (abs_nonneg z) he' 2,sq_abs z]
  have h := (abs_exp_sub_one_sub_id_le hi).trans hq
  rw [show 4*t*(1-exp z)-u^2 = -(4*t) * ((exp z-1-z)+(z + u^2/(4*t))) by field_simp;ring,
    abs_mul,abs_neg,abs_of_pos (by positivity : 0 < 4*t)]
  exact (mul_le_mul_of_nonneg_left ((abs_add_le ..).trans (add_le_add h hz)) (by positivity)).trans_eq
    (by ring)

variable [MeasurableSpace X] {μ : Measure X}

lemma Estimates.chord_bound (e : Estimates K a D B r) (p : Kernel μ K) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x y, dist x y ≤ t →
      |chord K t a x y - dist x y^2| ≤ (1+4*B)*t*dist x y^2 := by
  have hb := e.bound
  filter_upwards [self_mem_nhdsWithin,e.correction,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds e.radius),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1/(4*B) by positivity))]
    with t ht hv h₀ h₁ h₂ x y hd
  change 0 < t at ht
  have hh := (lt_div_iff₀ (show 0 < 4*B by positivity)).mp h₂
  have hi := chord_exp ht dist_nonneg hd (le_of_lt h₁) (show B*t ≤ 1/4 by linarith)
    (hv x y (hd.trans (le_of_lt h₀)))
  rw [exp_sub,exp_log (p.pos _ ht _ _),exp_log (p.pos _ ht _ _)] at hi
  exact hi

lemma Estimates.same_diag (e : Estimates K a D B r) (p : Kernel μ K) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x, K t x x = K t a a := by
  filter_upwards [self_mem_nhdsWithin,e.correction] with t ht he x
  have h := he x x (by rw [dist_self];exact e.radius.le)
  simp only [dist_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_div,
    add_zero,mul_zero,abs_nonpos_iff,sub_eq_zero] at h
  exact log_injOn_pos (p.pos t ht _ _) (p.pos t ht _ _) h
end Walk
end
end PolarHeat
