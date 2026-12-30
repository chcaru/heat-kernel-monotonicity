/-
The complex coefficient formula before dividing by the mass of the Jacobian measure.
-/
import PolarHeat.PolarRegularity
import PolarHeat.SpectralMinimum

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

variable {τ : Type} {D : Spectrum V τ}

namespace Average
variable (b : Average L μ K)
include b

theorem real_test (d : Law L R D) (hn : Natural R n) (hf : RadialEigen R L s f)
    (hs : ContDiff ℝ ∞ f) (ht : 0 < t) :
    (∫ x, jac R n x * f x * D.profile t x ∂μ) =
      f 0 * (∫ x, jac R n x * D.layer 0 x ∂μ) * exp (-s*t) := by
  let e := s / (2*π)^2
  have he : rate e = s := mul_div_cancel₀ _ (by positivity)
  have hg : Test L R e f := ⟨hf.periodic,hs,fun x hx => by rw [he];exact hf.equation x hx⟩
  rw [b.projection d.toRadialLaw hn hg ht,b.coefficient d.toRadialLaw hn hg d.heat d.pole,he]

variable [DiscreteTopology L] [IsZLattice ℝ L]

theorem complex_test (d : Law L R D) (hn : Natural R n) (hf : ComplexEigen R L s F)
    (ht : 0 < t) :
    pair μ R n F (fun x => (D.profile t x:ℂ)) =
      F 0 * ((∫ x, jac R n x * D.layer 0 x ∂μ : ℝ) : ℂ) * exp (-s*t) := by
  have hs := hf.smooth d.form d.weyl hn
  have h := b.integrable_pair (R := R) (n := n) (G := fun x => (D.profile t x:ℂ)) hf.cont
    (Complex.continuous_ofReal.comp (D.spatial ht).continuous)
  apply Complex.ext
  · change Complex.reCLM _ = _
    unfold pair
    rw [← Complex.reCLM.integral_comp_comm h]
    simp only [Complex.reCLM_apply,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,
      mul_zero,zero_mul,sub_zero]
    exact b.real_test d hn hf.1 (Complex.reCLM.contDiff.comp hs) ht
  change Complex.imCLM _ = _
  unfold pair
  rw [← Complex.imCLM.integral_comp_comm h]
  simp only [Complex.imCLM_apply,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
    mul_zero,zero_mul,zero_add,add_zero]
  exact b.real_test d hn hf.2 (Complex.imCLM.contDiff.comp hs) ht

end Average

end
end PolarHeat.Harmonic
