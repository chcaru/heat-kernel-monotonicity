/-
Complex form of translation invariance of a period average.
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

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem translate (hf : Continuous F) (hp : ∀ x z, z ∈ L → F (x-z) = F x) (a : V) :
    (∫ x, F (x+a) ∂μ) = ∫ x, F x ∂μ := by
  have h := b.complex_integrable hf
  have k : Integrable (fun x => F (x+a)) μ := b.complex_integrable (hf.comp (continuous_id'.add (continuous_const (y := a))))
  apply Complex.ext
  · change Complex.reCLM _ = Complex.reCLM _
    rw [← Complex.reCLM.integral_comp_comm h,← Complex.reCLM.integral_comp_comm k]
    exact b.shift (fun x => (F x).re) (Complex.continuous_re.comp hf) (fun x z hz => congrArg Complex.re (hp x z hz)) a
  change Complex.imCLM _ = Complex.imCLM _
  rw [← Complex.imCLM.integral_comp_comm h,← Complex.imCLM.integral_comp_comm k]
  exact b.shift (fun x => (F x).im) (Complex.continuous_im.comp hf) (fun x z hz => congrArg Complex.im (hp x z hz)) a

end Average

end
end PolarHeat.Harmonic
