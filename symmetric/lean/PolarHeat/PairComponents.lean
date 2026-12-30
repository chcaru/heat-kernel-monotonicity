/-
Real and imaginary parts of the polar bilinear pairing.
-/
import PolarHeat.PolarPairing

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a q : V} {e t : ℝ}

variable [FiniteDimensional ℝ V] {A B : Functional V}
    {θ : ℝ} {f g : V → ℝ} {F G : V → ℂ}

open MeasureTheory Module
variable [MeasurableSpace V] [BorelSpace V] {μ : Measure V} {K : Set V}
    [IsProbabilityMeasure μ] {n : ι → ℕ} {s : ℝ}

namespace Average
variable (b : Average L μ K)
include b

omit [FiniteDimensional ℝ V] in
lemma pair_re (hf : Continuous F) (hg : Continuous G) (R : ι → Factor V) (n : ι → ℕ) :
    (pair μ R n F G).re =
      (∫ x, jac R n x * (F x).re * (G x).re ∂μ) -
      (∫ x, jac R n x * (F x).im * (G x).im ∂μ) := by
  change Complex.reCLM _ = _
  unfold pair
  rw [← Complex.reCLM.integral_comp_comm (b.integrable_pair hf hg)]
  simp only [Complex.reCLM_apply,Complex.mul_re,Complex.mul_im,Complex.ofReal_im,
    Complex.ofReal_re,zero_mul,sub_zero,add_zero]
  apply integral_sub <;> apply b.integrable <;> have h := (jac_limited R n).1 <;> fun_prop

omit [FiniteDimensional ℝ V] in
lemma pair_im (hf : Continuous F) (hg : Continuous G) (R : ι → Factor V) (n : ι → ℕ) :
    (pair μ R n F G).im =
      (∫ x, jac R n x * (F x).re * (G x).im ∂μ) +
      (∫ x, jac R n x * (F x).im * (G x).re ∂μ) := by
  change Complex.imCLM _ = _
  unfold pair
  rw [← Complex.imCLM.integral_comp_comm (b.integrable_pair hf hg)]
  simp only [Complex.imCLM_apply,Complex.mul_re,Complex.mul_im,Complex.ofReal_im,
    Complex.ofReal_re,zero_mul,sub_zero,add_zero]
  apply integral_add <;> apply b.integrable <;> have h := (jac_limited R n).1 <;> fun_prop

end Average

end
end PolarHeat.Harmonic
