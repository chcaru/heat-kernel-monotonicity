/-
The complex bilinear pairing with the polar weight on a compact probability cell.
-/
import PolarHeat.RadialOrthogonality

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

omit [MeasurableSpace V] [BorelSpace V] in
lemma ComplexEigen.cont (h : ComplexEigen R L t F) : Continuous F := by
  have he : F = fun x => ((F x).re:ℂ) + (F x).im * Complex.I :=
    funext fun x => (Complex.re_add_im (F x)).symm
  rw [he]
  exact (Complex.continuous_ofReal.comp h.1.smooth.continuous).add
    ((Complex.continuous_ofReal.comp h.2.smooth.continuous).mul continuous_const)

omit [MeasurableSpace V] [BorelSpace V] in
lemma ComplexEigen.periods (h : ComplexEigen R L t F) (x : V) (z : V) (hz : z ∈ L) :
    F (x-z) = F x := Complex.ext (h.1.periodic _ z hz) (h.2.periodic _ z hz)

omit [MeasurableSpace V] [BorelSpace V] in
lemma ComplexEigen.inv (h : ComplexEigen R L t F) (k : group R) (x : V) :
    F (k.val x) = F x := Complex.ext (h.1.invariant _ _) (h.2.invariant _ _)

/-- Bilinear pairing. Complex conjugation is applied to the test when needed. -/
def pair (μ : Measure V) (R : ι → Factor V) (n : ι → ℕ) (F G : V → ℂ) :=
  ∫ x, (jac R n x : ℂ) * F x * G x ∂μ

omit [FiniteDimensional ℝ V] [BorelSpace V] in
lemma pair_comm (μ : Measure V) (R : ι → Factor V) (n : ι → ℕ) (F G : V → ℂ) :
    pair μ R n F G = pair μ R n G F := by
  unfold pair
  simp_rw [mul_right_comm _ (F _) (G _)]

namespace Average
variable (b : Average L μ K)
include b

omit [FiniteDimensional ℝ V] [InnerProductSpace ℝ V] in
lemma complex_integrable (h : Continuous F) : Integrable F μ := by
  obtain ⟨C,hC⟩ := b.compact.exists_bound_of_continuousOn h.continuousOn
  exact Integrable.of_bound h.aestronglyMeasurable C (b.carries.mono hC)

omit [FiniteDimensional ℝ V] in
lemma integrable_pair (h : Continuous F) (k : Continuous G) :
    Integrable (fun x => (jac R n x:ℂ)*F x*G x) μ :=
  b.complex_integrable (((Complex.continuous_ofReal.comp (jac_limited _ _).1).mul h).mul k)

end Average

end
end PolarHeat.Harmonic
