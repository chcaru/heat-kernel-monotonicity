/-
Fourier transform and unfolding of a Gaussian. This includes
the normalization and sign of the character in arbitrary dimension.
-/
import PolarHeat.Unfold

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

open Module MeasureTheory

variable {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ V)

open UnitAddTorus

variable [MeasurableSpace V] [BorelSpace V] {s : ℝ}

def gaussFactor (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (s : ℝ) : ℝ :=
  (π / s) ^ ((Module.finrank ℝ V : ℝ) / 2)

omit [DecidableEq ι] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
lemma gaussFactor_pos (hs : 0 < s) : 0 < gaussFactor V s :=
  Real.rpow_pos_of_pos (div_pos pi_pos hs) _

def wavePacket (s : ℝ) (n : ι → ℤ) (x : V) : ℂ :=
  mFourier (-n) (wrap b x) * (bell s x : ℂ)

theorem packet_integral (hs : 0 < s) (n : ι → ℤ) :
    (∫ x : V, wavePacket b s n x) =
      ((gaussFactor V s * bell (π ^ 2 / s) (frequency b n) : ℝ) : ℂ) := by
  have e := fourier_gaussian_innerProductSpace (b := (s : ℂ))
    (by simpa using hs) (-frequency b n)
  rw [Real.fourier_eq, norm_neg] at e
  refine Eq.trans ?_ (e.trans ?_)
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [wavePacket, wave_neg, Circle.smul_def, bell, Complex.ofReal_exp]
    push_cast
    rfl
  · rw [gaussFactor, bell, Complex.ofReal_mul, Complex.ofReal_cpow (by positivity),
      Complex.ofReal_exp]
    push_cast
    congr 2
    ring

omit [DecidableEq ι] [MeasurableSpace V] [BorelSpace V] in
theorem packet_sum (n : ι → ℤ) (x : V) :
    ∑' z : periods b, wavePacket b s n ((z : V) + x) =
      mFourier (-n) (wrap b x) * (theta (periods b) s x : ℂ) := by
  rw [theta, Complex.ofReal_tsum, ← tsum_mul_left, ← (Equiv.neg (periods b)).tsum_eq]
  apply tsum_congr
  intro z
  simp only [wavePacket, Equiv.neg_apply, Submodule.coe_neg, add_comm (-(z : V)), sub_eq_add_neg]
  rw [show wrap b (x + -(z : V)) = wrap b x from wrap_add b x (-z)]


def poissFactor (s : ℝ) : ℝ := (density b : ℝ) * gaussFactor V s

omit [DecidableEq ι] in
lemma poissFactor_pos (hs : 0 < s) : 0 < poissFactor b s :=
  mul_pos (by exact_mod_cast density_pos b) (gaussFactor_pos hs)

theorem heat_coeff (hs : 0 < s) (n : ι → ℤ)
    {f : C(UnitAddTorus ι, ℂ)} (hf : ∀ x : V, f (wrap b x) = theta (periods b) s x) :
    mFourierCoeff f n = ((poissFactor b s * bell (π ^ 2 / s) (frequency b n) : ℝ) : ℂ) := by
  have hi : Integrable (wavePacket b s n) := by
    by_contra hc
    have hz := integral_undef hc
    rw [packet_integral b hs n, Complex.ofReal_eq_zero] at hz
    exact (mul_pos (gaussFactor_pos hs) (exp_pos _)).ne' hz
  have hc : Continuous (wavePacket b s n) := by
    unfold wavePacket
    exact ((mFourier (-n)).continuous.comp (wrap_quotient b).continuous).mul
      (Complex.continuous_ofReal.comp (by unfold bell; fun_prop))
  have hu := unwrap b hc hi
  simp_rw [packet_sum b] at hu
  rw [coefficient b]
  simp_rw [hf]
  rw [← hu, packet_integral b hs n, poissFactor, mul_assoc, Complex.real_smul,
    Complex.ofReal_mul]

  push_cast
  rfl
end
end PolarHeat
