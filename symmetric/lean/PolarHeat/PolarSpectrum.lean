/-
A flat restriction of a heat expansion. Frequencies include the factor 2π. The rates are physical.
-/
import PolarHeat.HeatSeries
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {ι : Type} {t u : ℝ} {x v w : V} {z : ℝ × V}

structure Spectrum (V ι : Type) [NormedAddCommGroup V] where
  rate : ι → ℝ
  freq : ι → V
  coeff : ι → ℂ
  energy : ∀ i, ‖freq i‖ ^ 2 ≤ rate i
  finite : ∀ B, {i | rate i ≤ B}.Finite
  trace : ∀ t, 0 < t → Summable (fun i => ‖coeff i‖ * exp (-rate i * t))

namespace Spectrum

variable (D : Spectrum V ι)

omit [InnerProductSpace ℝ V]

lemma nonneg (i : ι) : 0 ≤ D.rate i := (sq_nonneg _).trans (D.energy _)

lemma size (i : ι) : ‖D.freq i‖ ≤ D.rate i + 1 := by
  nlinarith [D.energy i,sq_nonneg (‖D.freq i‖ - 1)]

lemma decay (ht : 0 < t) (i : ι) :
    D.rate i * exp (-D.rate i * t) ≤ (2/t)*exp (-D.rate i * (t/2)) := by
  have h : D.rate i * (t/2) ≤ exp (D.rate i * (t/2)) := by
    linarith [add_one_le_exp (D.rate i * (t/2))]
  have he := mul_le_mul_of_nonneg_right h (exp_pos (-D.rate i * t)).le
  rw [← exp_add,show D.rate i * (t/2) + -D.rate i * t = -D.rate i * (t/2) by ring] at he
  rw [div_mul_eq_mul_div,le_div_iff₀ ht]
  linarith

def majorant (t : ℝ) (i : ι) :=
  ‖D.coeff i‖ * exp (-D.rate i * t) * (D.rate i + ‖D.freq i‖)

lemma majorant_sum (ht : 0 < t) : Summable (D.majorant t) := by
  have h := ((D.trace (t/2) (half_pos ht)).mul_right (2/t)).mul_right 2
  apply Summable.of_nonneg_of_le _ _ (h.add (D.trace t ht))
  · intro i
    exact mul_nonneg (mul_nonneg (norm_nonneg _) (exp_pos _).le)
      (add_nonneg (D.nonneg _) (norm_nonneg _))
  intro i
  simp only [majorant]
  have he := mul_le_mul_of_nonneg_left (D.decay ht i) (norm_nonneg (D.coeff i))
  have hf := mul_le_mul_of_nonneg_left (D.size i)
    (mul_nonneg (norm_nonneg (D.coeff i)) (exp_pos (-D.rate i * t)).le)
  linarith

end Spectrum
end
end PolarHeat
