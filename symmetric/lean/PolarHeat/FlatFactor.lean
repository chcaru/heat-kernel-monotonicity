/-
The unit-mass normalization in physical time, its Fourier
coefficients and the semigroup law.
-/
import PolarHeat.FourierProduct

open Finset Real Filter
open scoped Topology

namespace PolarHeat.FlatLaw
noncomputable section



open UnitAddTorus Module MeasureTheory

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {ι : Type} [Fintype ι]

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (b : Basis ι ℝ V) {s t : ℝ}


def scale (t : ℝ) : ℝ := (poissFactor b (4*t)⁻¹)⁻¹

lemma scale_pos (ht : 0 < t) : 0 < scale b t :=
  inv_pos.mpr (poissFactor_pos b (by positivity))

def profile (ht : 0 < t) : C(UnitAddTorus ι,ℂ) :=
  (scale b t : ℂ) • (wrap_descend b (by positivity : 0 < (4*t)⁻¹)).choose

theorem profile_apply (ht : 0 < t) (x : V) :
    profile b ht (wrap b x) = (↑(scale b t * theta (periods b) (4*t)⁻¹ x) : ℂ) := by
  rw [profile,ContinuousMap.smul_apply,smul_eq_mul,
    (wrap_descend b (by positivity : 0 < (4*t)⁻¹)).choose_spec]
  simp

variable [DecidableEq ι]

lemma coeff (ht : 0 < t) (n : ι → ℤ) :
    mFourierCoeff (profile b ht) n = ↑(exp (-eig b n * t)) := by
  have hs : 0 < (4*t)⁻¹ := by positivity
  generalize hq : (wrap_descend b hs).choose = g
  have h : ∀ x : V, g (wrap b x) = theta (periods b) (4*t)⁻¹ x :=
    hq ▸ (wrap_descend b hs).choose_spec
  have e : mFourierCoeff (profile b ht) n = (scale b t : ℂ) * mFourierCoeff g n := by
    simp only [profile,mFourierCoeff,ContinuousMap.smul_apply,smul_eq_mul,← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [hq]
    ring
  rw [e,heat_coeff b hs n h,bell,scale,← Complex.ofReal_mul,inv_mul_cancel_left₀
    (poissFactor_pos b hs).ne',eig]
  congr 2
  field_simp


theorem profile_mass (ht : 0 < t) : ∫ y,profile b ht y = 1 := by
  have e := coeff b ht 0
  simpa [mFourierCoeff,mFourier_zero,eig,frequency] using e

theorem semigroup (hs : 0 < s) (ht : 0 < t) :
    convolution (profile b hs) (profile b ht) = profile b (add_pos hs ht) := by
  have he : mFourierCoeff (convolution (profile b hs) (profile b ht)) =
      mFourierCoeff (profile b (add_pos hs ht)) := by
    funext n
    rw [convolution_coeff,coeff,coeff,coeff,mul_add,Real.exp_add,Complex.ofReal_mul]
  have h : Summable (mFourierCoeff (profile b (add_pos hs ht))) :=
    (Complex.summable_ofReal.mpr (spectral_sum b (add_pos hs ht))).congr
      fun n => (coeff b _ n).symm
  ext x
  have e := hasSum_mFourier_series_apply_of_summable (he.symm ▸ h :
    Summable (mFourierCoeff (convolution (profile b hs) (profile b ht)))) x
  rw [he] at e
  exact e.unique (hasSum_mFourier_series_apply_of_summable h x)
end
end PolarHeat.FlatLaw
