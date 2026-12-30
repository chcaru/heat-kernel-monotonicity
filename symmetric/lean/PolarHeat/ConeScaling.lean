/-
Exact centered square-root rescaling for the first endpoint of the weighted integral.
-/
import PolarHeat.ConeMass
import PolarHeat.WeightedEvolution
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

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

lemma translate_scale (f : V → ℝ) (y : V) (hu : 0 < u) :
    (∫ x, f x) = ∫ z, u^(finrank ℝ V) * f (y+u • z) := by
  rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg (hR := hu.le)
    volume (fun z => f (y+z)) u,smul_eq_mul,integral_add_left_eq_self,
    mul_inv_cancel_left₀ (pow_ne_zero _ hu.ne')]

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
lemma pulse_sqrt (b : ℝ) (hu : 0 < u) (x : V) :
    pulse b u (√u • x) = u^(-b) * bell x := by
  rw [pulse_eq,norm_smul,mul_pow,Real.norm_of_nonneg (sqrt_nonneg _),sq_sqrt hu.le,bell]
  congr 2
  field_simp

omit [MeasurableSpace V] [BorelSpace V] in
lemma W_sqrt (h : StarFlow R G) (e : Line R q d) (hu : 0 < u) (s : ℝ) (z : V) :
    (√u)^(finrank ℝ V) * W R q (s • d + √u • z) *
      Y R q d u s (s • d + √u • z) = gauss R q (incident R q) z := by
  have hp : (√u)^(finrank ℝ V) * (√u)^(height R (incident R q)) = u^(beta R q) := by
    rw [← pow_add,← rpow_natCast,← rpow_div_two_eq_sqrt _ hu.le,beta,degree_eq h]
    push_cast
    rfl
  rw [W_move e,Y,add_sub_cancel_left,pulse_sqrt _ hu,W,weight_scale _ _ _ _ (sqrt_nonneg _),
    ← mul_assoc _ _ (weight R q (incident R q) z),hp,rpow_neg hu.le,gauss]
  field_simp

namespace LocalData
variable (m : LocalData R G q d)

def amplitude (t s u : ℝ) (x : V) :=
  m.a.B d u s x * m.χ x * m.a.U G (t-u) x

lemma I_eq (hu : 0 < u) (t s : ℝ) :
    m.I t u s = ∫ z, gauss R q (incident R q) z * m.amplitude t s u (s • d + √u • z) := by
  rw [I,translate_scale _ (s • d) (sqrt_pos.mpr hu)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  dsimp only
  rw [← W_sqrt m.flow m.line hu s z]
  unfold amplitude integrand test Gauge.kernel
  ring
end LocalData
end
end PolarHeat.Stratum
