/-
Bilinear orthogonality for different invariant eigenvalues, with both complex components.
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

theorem orthogonal_eigen (p : CentralForm R L) (hn : Natural R n)
    (hf : ComplexEigen R L t F) (hg : ComplexEigen R L s G) (he : t ≠ s) :
    pair μ R n F G = 0 := by
  have h := b.integrable_pair (R := R) (n := n) hf.cont hg.cont
  have h₁ {f g : V → ℝ} (a : RadialEigen R L t f) (c : RadialEigen R L s g) :
      Integrable (fun x => jac R n x * f x * g x) μ :=
    b.integrable (((jac_limited _ _).1.mul a.smooth.continuous).mul c.smooth.continuous)
  apply Complex.ext
  · change Complex.reCLM _ = 0
    unfold pair
    rw [← Complex.reCLM.integral_comp_comm h]
    simp only [Complex.reCLM_apply,Complex.mul_re,Complex.mul_im,Complex.ofReal_im,
      Complex.ofReal_re,zero_mul,sub_zero,add_zero]
    rw [integral_sub (h₁ hf.1 hg.1) (h₁ hf.2 hg.2),b.eigen_integral p hn hf.1 hg.1 he,
      b.eigen_integral p hn hf.2 hg.2 he,sub_zero]
  change Complex.imCLM _ = 0
  unfold pair
  rw [← Complex.imCLM.integral_comp_comm h]
  simp only [Complex.imCLM_apply,Complex.mul_im,Complex.mul_re,Complex.ofReal_im,
    Complex.ofReal_re,zero_mul,sub_zero,add_zero]
  rw [integral_add (h₁ hf.1 hg.2) (h₁ hf.2 hg.1),b.eigen_integral p hn hf.1 hg.2 he,
    b.eigen_integral p hn hf.2 hg.1 he,add_zero]

end Average

end
end PolarHeat.Harmonic
