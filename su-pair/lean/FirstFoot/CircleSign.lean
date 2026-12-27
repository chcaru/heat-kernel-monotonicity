/-
Sign transfer in a half strip. The upper boundary data change sign at
most once. The lower data are nonnegative and supported strictly to the
right of the point where the normal derivative is tested. A comparison
of weights replaces a topological separation argument.
-/
import FirstFoot.CircleBoundary
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open Real Set Filter
open scoped Topology

namespace HeatKernel.FirstFoot.Circle
noncomputable section

open MeasureTheory

/-- The two signed boundary counts at a particular argument t. -/
structure Sides (T a r t N P : ℝ) : Prop where
  site : t ∈ Icc 0 T
  neg : N < 0 → t ≤ r
  pos : 0 < N → r ≤ t
  lower : 0 ≤ P
  support : 0 < P → a < t

variable {T a r t N P u v : ℝ}

theorem Sides.point (h : Sides T a r t N P) (ht : 0 < T)
    (ha : a ∈ Icc 0 T) (hr : r ∈ Icc 0 T) (hu : Valid u) (hv : Valid v) :
    K T u t*N + K T v t*P ≤
      K T u r/J T 1 a r * (J T 1 a t*N + J T (-1) a t*P) := by
  let R := K T u r/J T 1 a r
  have hR : 0 < R := div_pos (hu.Kpos ht r) (J_pos ht a r)
  have h1 : K T u t*N ≤ R * (J T 1 a t*N) := by
    rw [← mul_assoc]
    rcases lt_trichotomy N 0 with hn|hn|hn
    · have he := hu.phase_ratio ht ha.1 ha.2 h.site hr (h.neg hn)
      exact mul_le_mul_of_nonpos_right ((le_div_iff₀ (J_pos ht a t)).mp he) hn.le
    · rw [hn,mul_zero,mul_zero]
    · have he := hu.phase_ratio ht ha.1 ha.2 hr h.site (h.pos hn)
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (J_pos ht a t)).mp he) hn.le
  have h2 : K T v t*P ≤ R * (J T (-1) a t*P) := by
    rw [← mul_assoc]
    rcases h.lower.eq_or_lt with hp|hp
    · rw [← hp,mul_zero,mul_zero]
    refine mul_le_mul_of_nonneg_right ?_ hp.le
    have hl := Circle.lower hv ht ha.1 (h.support hp) h.site.2
    have he : 1 ≤ R * (2*cosh a) := by
      rw [show R = K T u r/J T 1 a r from rfl, div_mul_eq_mul_div,
        le_div_iff₀ (J_pos ht a r)]
      linarith only [upper hu ht a r]
    exact le_trans (by simpa only [one_mul,mul_assoc] using
      mul_le_mul_of_nonneg_right he (hv.Kpos ht t).le) (mul_le_mul_of_nonneg_left hl hR.le)
  rw [mul_add]
  exact add_le_add h1 h2

def normal (T a : ℝ) (N P : ℝ → ℝ) (t : ℝ) :=
  J T 1 a t * N t + J T (-1) a t * P t

theorem transfer_bound {N P : ℝ → ℝ} {μ : Measure ℝ}
    (ht : 0 < T) (ha : a ∈ Icc 0 T) (hr : r ∈ Icc 0 T) (hu : Valid u) (hv : Valid v)
    (hs : ∀ᵐ t ∂μ, Sides T a r t (N t) (P t))
    (hi : Integrable (fun t => K T u t*N t) μ)
    (hj : Integrable (fun t => K T v t*P t) μ)
    (hd : ∫ t, normal T a N P t ∂μ < 0) :
    (∫ t, K T u t*N t ∂μ) + (∫ t, K T v t*P t ∂μ) ≤
      (∫ t, normal T a N P t ∂μ)/(2*cosh a) := by
  have hnorm : Integrable (normal T a N P) μ :=
    by_contra fun hn => hd.ne (integral_undef hn)
  have hR : 1/(2*cosh a) ≤ K T u r/J T 1 a r := by
    rw [div_le_div_iff₀ (by positivity) (J_pos ht a r)]
    linarith only [upper hu ht a r]
  rw [← integral_add hi hj, div_eq_mul_one_div, mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonpos_right hR hd.le)
  rw [← integral_const_mul]
  exact integral_mono_ae (hi.add hj) (hnorm.const_mul _)
    (hs.mono fun _ h => h.point ht ha hr hu hv)

/-- The sign of one boundary derivative controls a two-parameter family
of interior observations. The two parameters can vary independently. -/
theorem sign_transfer {N P : ℝ → ℝ} {μ : Measure ℝ}
    (ht : 0 < T) (ha : a ∈ Icc 0 T) (hr : r ∈ Icc 0 T) (hu : Valid u) (hv : Valid v)
    (hs : ∀ᵐ t ∂μ, Sides T a r t (N t) (P t))
    (hi : Integrable (fun t => K T u t*N t) μ)
    (hj : Integrable (fun t => K T v t*P t) μ)
    (hd : ∫ t, normal T a N P t ∂μ < 0) :
    0 ≤ (∫ t, K T v t*P t ∂μ) ∧
      (∫ t, K T u t*N t ∂μ) + (∫ t, K T v t*P t ∂μ) < 0 := by
  constructor
  · exact integral_nonneg_of_ae (hs.mono fun t h => mul_nonneg (hv.Kpos ht t).le h.lower)
  exact lt_of_le_of_lt (transfer_bound ht ha hr hu hv hs hi hj hd)
    (div_neg_of_neg_of_pos hd (by positivity))

end
end HeatKernel.FirstFoot.Circle
