/-
Uniform C¹ expansion of the contracted Gaussian average, including the second-order remainder.
-/
import PolarHeat.AveragedTaylor
import PolarHeat.StratumJet

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Geometry Riemann Module MeasureTheory
open scoped ContDiff
variable {a v : V} {s u : ℝ} {f : V → ℝ} {F H : ℝ × V → ℝ}

variable [FiniteDimensional ℝ V] {g : V → ℝ} {G : ℝ → V → ℝ}

open Metric
variable [MeasurableSpace V] [BorelSpace V]

theorem average_bound (R : ι → Factor V) (q : V) (h : ContDiff ℝ ∞ F)
    (k : HasCompactSupport F) :
    ∃ C : ℝ, 0 < C ∧ ∀ r s, |average R q F r s - μ0 R q * F (s,0) -
      r^2 / 2 * trace2 R q F s| ≤ C * r^4 := by
  obtain ⟨C,hC,hb⟩ := symmetric_slice h k
  let J := ∫ z, density R q z * (1+‖z‖)^4
  refine ⟨C*(|J|+1),by positivity,fun r s => ?_⟩
  have he : |∫ z, density R q z * remainder2 F s r z| ≤
      ∫ z, C * r^4 * (density R q z * (1+‖z‖)^4) := by
    refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
      (Eventually.of_forall fun z => abs_nonneg _) ((gauss_moment R q (thru R q) 4).const_mul _)
      (Eventually.of_forall ?_))
    intro z
    dsimp only
    have hn : 0 ≤ density R q z := gauss_nonneg ..
    rw [abs_mul,abs_of_nonneg hn,mul_left_comm (C*r^4)]
    exact mul_le_mul_of_nonneg_left (hb s r z) hn
  rw [integrated_remainder _ _ h.continuous k,abs_mul,abs_of_pos two_pos,integral_const_mul] at he
  have hh : C*r^4*J ≤ C*(|J|+1)*r^4 := by
    rw [mul_right_comm C (|J|+1)]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by simp)) (by positivity)
  exact (le_mul_of_one_le_left (abs_nonneg _) (by norm_num : (1:ℝ) ≤ 2)).trans (he.trans hh)

def convolve (R : ι → Factor V) (q : V) (F : ℝ × V → ℝ) (δ t : ℝ) :=
  average R q F (√(δ*t))

lemma convolution_bound (R : ι → Factor V) (q : V) (h : ContDiff ℝ ∞ F)
    (k : HasCompactSupport F) {δ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, 0 < t → ∀ s,
      |convolve R q F δ t s - μ0 R q * F (s,0) - t * (δ/2 * trace2 R q F s)| ≤ C*t^2 := by
  obtain ⟨C,hC,hb⟩ := average_bound R q h k
  refine ⟨C*δ^2,by positivity,fun t ht s => ?_⟩
  have he := hb (√(δ*t)) s
  rw [show 4 = 2*2 from rfl,pow_mul,sq_sqrt (by positivity),mul_pow,← mul_assoc C] at he
  unfold convolve
  rwa [show t * (δ/2 * trace2 R q F s) = δ*t/2 * trace2 R q F s by ring]

theorem convolution_expansion (R : ι → Factor V) (q : V) (h : ContDiff ℝ ∞ F)
    (k : HasCompactSupport F) {δ : ℝ} (hd : 0 < δ) :
    Expansion (convolve R q F δ) (fun s => μ0 R q * F (s,0))
      (fun s => δ/2 * trace2 R q F s) := by
  have hk : HasCompactSupport (D clock F) := k.fderiv_apply ℝ _
  obtain ⟨C,hC,hb⟩ := convolution_bound R q h k hd
  obtain ⟨A,hA,he⟩ := convolution_bound R q (smoothD h _) hk hd
  refine ⟨(contDiff_const.mul (h.comp (contDiff_id.prodMk contDiff_const))).contDiffAt,
    (contDiff_const.mul (trace2_smooth R q h)).contDiffAt, max C A,lt_max_of_lt_left hC,?_⟩
  filter_upwards [atStart_pos] with p hp
  refine ⟨(average_reg R q h k _).contDiffAt,
    (hb _ hp _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)),?_⟩
  unfold convolve
  rw [(average_deriv R q h k _ p.2).deriv,((slice_time h p.2 0).const_mul (μ0 R q)).deriv,
    ((trace2_deriv R q h p.2).const_mul (δ/2)).deriv]
  exact (he _ hp _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
end
end PolarHeat.Stratum
