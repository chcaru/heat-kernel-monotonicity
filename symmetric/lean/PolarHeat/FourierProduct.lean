/-
Convolution on the probability torus, in the same Fourier
coordinates used for the Poisson identity.
-/
import PolarHeat.Poisson
import Mathlib.MeasureTheory.Integral.Prod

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


lemma plus (n : ι → ℤ) (x y : UnitAddTorus ι) :
    mFourier n (x+y) = mFourier n x * mFourier n y := by
  simp only [mFourier,ContinuousMap.coe_mk,Pi.add_apply,fourier_apply,smul_add,AddCircle.toCircle_add,Circle.coe_mul,prod_mul_distrib]

def convolution (f g : C(UnitAddTorus ι,ℂ)) : C(UnitAddTorus ι,ℂ) where
  toFun x := ∫ y,f y*g (x-y)
  continuous_toFun := by
    have h : Continuous (Function.uncurry fun x y => f y * g (x-y)) := by
      unfold Function.uncurry;fun_prop
    simpa only [setIntegral_univ] using! continuous_parametric_integral_of_continuous
      (μ := volume) h isCompact_univ

lemma convolution_coeff (f g : C(UnitAddTorus ι,ℂ)) (n : ι → ℤ) :
    mFourierCoeff (convolution f g) n = mFourierCoeff f n * mFourierCoeff g n := by
  have h : Continuous (Function.uncurry fun x y =>
      mFourier (-n) x * (f y * g (x-y))) := by
    unfold Function.uncurry;fun_prop
  simp only [convolution,mFourierCoeff,ContinuousMap.coe_mk,smul_eq_mul]
  conv_lhs => enter [2,x];rw [← integral_const_mul]
  rw [integral_integral_swap_of_hasCompactSupport h (HasCompactSupport.of_compactSpace _),
    ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with y
  rw [← integral_add_left_eq_self (fun x => mFourier (-n) x * (f y * g (x-y))) y,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [plus,add_sub_cancel_left]
  ring
end
end PolarHeat.FlatLaw
