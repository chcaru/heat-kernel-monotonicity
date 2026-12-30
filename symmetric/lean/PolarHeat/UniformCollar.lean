/-
A common exponential gain in the cutoff collar and a uniform bound on the full defect.
-/
import PolarHeat.UniformTrialSize


open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

open Real
namespace Family

variable {g : E → E → Form E} {f : E → E → ℝ}
    (hg : ContDiff ℝ ∞ (Function.uncurry g)) (h : ∀ p, Normalized (g p))

variable {χ : E → ℝ}
variable {S : Set E} (c : Truncation χ) (hs : IsCompact S)

open Riemann
include hg h c hs

theorem annulus (n : ℕ) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ p ∈ S, ∀ x ∈ tsupport χ,
      2 * leader t x * |fringe (g p) χ n t x / t| ≤ exp (-R/(4*t)) := by
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp c.near
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod
    (hs.prod (show IsCompact (tsupport χ) from c.compact))).exists_bound_of_continuousOn
      (collar hg h c.smooth n).continuous.continuousOn
  refine ⟨r^2/2,by positivity,?_⟩
  filter_upwards [gaussian_gain (half_lt_self (sq_pos_of_pos hr)) (2*|C|) (-halfDim E - 1),
    Ioo_mem_nhdsGT one_pos] with t hb ht p hp' x hx
  by_cases hy : x ∈ ball (0:E) r
  · have he : χ =ᶠ[𝓝 x] fun _ => 1 := Filter.mem_of_superset (isOpen_ball.mem_nhds hy) hu
    rw [fringe_vanish he,zero_div,abs_zero,mul_zero]
    exact (exp_pos _).le
  have hi : r ≤ ‖x‖ := by simpa [mem_ball] using hy
  have hf : |fringe (g p) χ n t x| ≤ C := hC (t,p,x) ⟨⟨ht.1.le,ht.2.le⟩,hp',hx⟩
  have hp := ht.1
  have he : exp (-(‖x‖^2)/(4*t)) ≤ exp (-(r^2)/(4*t)) :=
    exp_le_exp.mpr (div_le_div_of_nonneg_right
      (neg_le_neg (pow_le_pow_left₀ hr.le hi 2)) (by positivity))
  rw [abs_div,abs_of_pos hp,leader_eq]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
    (rpow_pos_of_pos hp _).le) (by norm_num : (0:ℝ) ≤ 2))
    (div_le_div_of_nonneg_right (hf.trans (le_abs_self _)) hp.le)
    (by positivity) (by positivity)).trans ?_
  rw [rpow_sub_one hp.ne'] at hb
  exact le_trans (le_of_eq (by ring)) hb

theorem dominates (n : ℕ) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ p ∈ S, ∀ x,
      2 * |defectTerm (g p) χ (n+1) t x| ≤ t^n * cutoff (g p) χ (n+1) t x + exp (-R/(4*t)) := by
  obtain ⟨R,hR,hf⟩ := annulus hg h c hs (n+1)
  refine ⟨R,hR,?_⟩
  filter_upwards [hf,bulk hg h c hs (n+1),self_mem_nhdsWithin] with t ha hb ht p hp x
  change 0 < t at ht
  by_cases hx : x ∈ tsupport χ
  · have hl := leader_pos ht x
    have he := mul_le_mul_of_nonneg_left (hb p hp x hx).le
      (mul_nonneg (mul_nonneg (pow_nonneg ht.le n) (c.nonneg x)) hl.le)
    rw [defectTerm,abs_mul,abs_of_pos hl,cutoff,kernelSum]
    have hv := abs_sub (fringe (g p) χ (n+1) t x / t)
      (t^(n+1) * χ x * delta (g p) (coeff (g p) (n+1)) x)
    rw [abs_mul,abs_of_nonneg (mul_nonneg (pow_nonneg ht.le _) (c.nonneg _))] at hv
    have hw := mul_le_mul_of_nonneg_left hv hl.le
    rw [pow_succ] at hw ⊢
    linarith only [he,hw,ha p hp x hx]
  obtain ⟨hu,hv⟩ := cutoff_off (g := g p) (n := n+1) (t := t)
    (notMem_tsupport_iff_eventuallyEq.mp hx)
  rw [hu,hv,abs_zero,mul_zero,mul_zero,zero_add]
  exact (exp_pos _).le
end Family
end
end PolarHeat.Geometry
