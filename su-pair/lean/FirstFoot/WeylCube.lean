/-
The determinant-one torus with its normalized parameter measure.
Eliminating coordinate b from a cube makes the frequency differences
visible, without a fundamental-region choice.
-/
import FirstFoot.WeylPlain
import Mathlib.MeasureTheory.Integral.Pi

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Weyl
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {n : ℕ} {t : ℝ} {u : Vec n}

open MeasureTheory

def cube (n : ℕ) : Measure (Vec n) :=
  Measure.pi fun _ => volume.restrict (Set.Ioc (0:ℝ) 1)

theorem cube_unit (n : ℕ) : cube n Set.univ = 1 := by
  simp [cube,Measure.pi_univ,Real.volume_Ioc]

instance (n : ℕ) : IsProbabilityMeasure (cube n) := ⟨cube_unit n⟩

def chart (b : Fin n) (x : Vec n) : Vec n :=
  fun i => x i - if i = b then ∑ j, x j else 0

theorem chart_sum (b : Fin n) (x : Vec n) : ∑ i, chart b x i = 0 := by
  simp [chart,sum_sub_distrib]

def relative (b : Fin n) (m : Fin n → ℤ) := fun i => m i - m b

theorem wave_chart (b : Fin n) (m : Fin n → ℤ) (x : Vec n) :
    wave m (chart b x) = wave (relative b m) x := by
  have hs : (∑ i, (m i:ℂ)*(chart b x i:ℂ)) =
      ∑ i, (relative b m i:ℂ)*(x i:ℂ) := by
    simp [chart,relative,mul_sub,sub_mul,sum_sub_distrib,apply_ite Complex.ofReal,mul_ite,← mul_sum]
  simp only [wave,oscillation,freq,← Complex.exp_sum,mul_assoc,← mul_sum,hs]

theorem osc_conj (k : ℤ) (x : ℝ) : conj (oscillation k x) = oscillation (-k) x := by
  simp only [oscillation,freq,← Complex.exp_conj,map_mul,map_ofNat,Complex.conj_ofReal,
    Complex.conj_I,map_intCast,Int.cast_neg]
  ring_nf

theorem waves_chart (b : Fin n) (m p : Fin n → ℤ) (x : Vec n) :
    wave m (chart b x) * conj (wave p (chart b x)) =
      wave (relative b m - relative b p) x := by
  rw [wave_chart,wave_chart]
  simp only [wave,map_prod,← prod_mul_distrib,osc_conj,osc_add,Pi.sub_apply,sub_eq_add_neg]

theorem wave_integral (m : Fin n → ℤ) :
    (∫ x, wave m x ∂cube n) = if m = 0 then 1 else 0 := by
  simp only [cube,wave]
  rw [integral_fintype_prod_eq_prod (fun i y => oscillation (m i) y)]
  simp only [osc_integral]
  split
  · subst m; simp
  rename_i hm
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hm
  exact prod_eq_zero (mem_univ i) (if_neg hi)

theorem waves_integral (b : Fin n) (m p : Fin n → ℤ) :
    (∫ x, wave m (chart b x) * conj (wave p (chart b x)) ∂cube n) =
      if relative b m = relative b p then 1 else 0 := by
  simp only [waves_chart,wave_integral,sub_eq_zero]

end
end HeatKernel.FirstFoot.Weyl
