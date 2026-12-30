/-
With probability normalization the orthogonal heat coefficient is given by the conjugate value at zero.
-/
import PolarHeat.PolarHeatTest
import PolarHeat.SpectralReconstruction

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

omit [FiniteDimensional ℝ V] [BorelSpace V] in
lemma pair_star (μ : Measure V) (R : ι → Factor V) (n : ι → ℕ) (F : V → ℂ) :
    pair μ R n (star F) (star (star F)) = pair μ R n F (star F) := by
  rw [star_star,pair_comm]

/-- Squared norm for the Jacobian measure normalized to have mass one. -/
def polarNormSq (μ : Measure V) (R : ι → Factor V) (n : ι → ℕ) (F : V → ℂ) :=
  pair μ R n F (star F) / (∫ x, jac R n x ∂μ : ℝ)

/-- Orthogonal coefficient of F in the direction G. -/
def polarCoefficient (μ : Measure V) (R : ι → Factor V) (n : ι → ℕ) (F G : V → ℂ) :=
  pair μ R n F (star G) / pair μ R n G (star G)

variable {τ : Type} {D : Spectrum V τ}

namespace Average
variable (b : Average L μ K)
include b

lemma jacobian_mass (p : CentralForm R L) (n : ι → ℕ) :
    0 < ∫ x, jac R n x ∂μ := by
  obtain ⟨x,hx⟩ := (free_dense p).nonempty
  exact b.positive (jac_limited R n).1 (jac_periodic p n) (jac_nonneg R n) (jac_pos _ hx)

variable [DiscreteTopology L] [IsZLattice ℝ L]

theorem heat_coefficient (d : Law L R D) (hn : Natural R n) (hd : ∀ x, D.layer 0 x = 1)
    (hf : ComplexEigen R L s F) (ht : 0 < t) :
    polarCoefficient μ R n (fun x => (D.profile t x:ℂ)) F =
      star (F 0) / polarNormSq μ R n F * exp (-s*t) := by
  rw [polarCoefficient,pair_comm,b.complex_test d hn hf.conj ht]
  simp only [hd,mul_one,Pi.star_apply,polarNormSq]
  rw [div_div_eq_mul_div,mul_div_right_comm]

theorem equal_conjugate_coefficients (d : Law L R D) (hn : Natural R n)
    (hf : ComplexEigen R L s F) (he : (F 0).im = 0) (ht : 0 < t) :
    polarCoefficient μ R n (fun x => (D.profile t x:ℂ)) (star F) =
    polarCoefficient μ R n (fun x => (D.profile t x:ℂ)) F := by
  have h : star (F 0) = F 0 := by
    change starRingEnd ℂ _ = _
    exact Complex.conj_eq_iff_im.mpr he
  rw [polarCoefficient,polarCoefficient,pair_star,star_star,pair_comm,
    b.complex_test d hn hf ht,pair_comm (F := fun x => (D.profile t x:ℂ)) (G := star F),b.complex_test d hn hf.conj ht,
    Pi.star_apply,h]

end Average

end
end PolarHeat.Harmonic
