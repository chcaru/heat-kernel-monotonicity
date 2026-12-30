/-
Exponential suppression on the cutoff annulus and relative control of the bulk residual.
-/
import PolarHeat.CutoffBounds

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {g : E → Form E} {x : E} {z : E × E}

variable {G : Form E} {ι : Type} [Fintype ι] {a : ι → E}
    {f u v : E → ℝ}

open Real Module

variable {t : ℝ}

variable {χ : E → ℝ} {n : ℕ}

open Riemann

namespace Truncation
variable (c : Truncation χ) (h : Normalized g)
include c h

theorem annulus (n : ℕ) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ tsupport χ,
      2 * leader t x * |fringe g χ n t x / t| ≤ exp (-R/(4*t)) := by
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp c.near
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod
    (show IsCompact (tsupport χ) from c.compact)).exists_bound_of_continuousOn
      (h.fringe_smooth c.smooth n).continuous.continuousOn
  refine ⟨r^2/2,by positivity,?_⟩
  filter_upwards [gaussian_gain (half_lt_self (sq_pos_of_pos hr)) (2*|C|) (-halfDim E - 1),
    Ioo_mem_nhdsGT one_pos] with t hb ht x hx
  by_cases hy : x ∈ ball (0:E) r
  · have he : χ =ᶠ[𝓝 x] fun _ => 1 := Filter.mem_of_superset (isOpen_ball.mem_nhds hy) hu
    rw [fringe_vanish he,zero_div,abs_zero,mul_zero]
    exact (exp_pos _).le
  have hi : r ≤ ‖x‖ := by simpa [mem_ball] using hy
  have hf : |fringe g χ n t x| ≤ C := hC (t,x) ⟨⟨ht.1.le,ht.2.le⟩,hx⟩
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
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x,
      2 * |defectTerm g χ (n+1) t x| ≤ t^n * cutoff g χ (n+1) t x + exp (-R/(4*t)) := by
  obtain ⟨R,hR,hf⟩ := c.annulus h (n+1)
  refine ⟨R,hR,?_⟩
  filter_upwards [hf,c.bulk h (n+1),self_mem_nhdsWithin] with t ha hb ht x
  change 0 < t at ht
  by_cases hx : x ∈ tsupport χ
  · have hl := leader_pos ht x
    have he := mul_le_mul_of_nonneg_left (hb x hx).le
      (mul_nonneg (mul_nonneg (pow_nonneg ht.le n) (c.nonneg x)) hl.le)
    rw [defectTerm,abs_mul,abs_of_pos hl,cutoff,kernelSum]
    have hv := abs_sub (fringe g χ (n+1) t x / t)
      (t^(n+1) * χ x * delta g (coeff g (n+1)) x)
    rw [abs_mul,abs_of_nonneg (mul_nonneg (pow_nonneg ht.le _) (c.nonneg _))] at hv
    have hw := mul_le_mul_of_nonneg_left hv hl.le
    rw [pow_succ] at hw ⊢
    linarith only [he,hw,ha x hx]
  obtain ⟨hu,hv⟩ := cutoff_off (g := g) (n := n+1) (t := t)
    (notMem_tsupport_iff_eventuallyEq.mp hx)
  rw [hu,hv,abs_zero,mul_zero,mul_zero,zero_add]
  exact (exp_pos _).le
end Truncation
end
end PolarHeat.Geometry
