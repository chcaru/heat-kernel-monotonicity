/-
Functions with different coweight characters are orthogonal in the Jacobian measure.
-/
import PolarHeat.PolarShift
import PolarHeat.CoweightCharacter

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

theorem orthogonal_character (p : CentralForm R L) (hf : ComplexEigen R L t F)
    (hg : ComplexEigen R L s G) (hz : integerOn (rootLattice R) z)
    (hu : ∀ x, F (x+z) = F x * exponential u z)
    (hv : ∀ x, G (x+z) = G x * exponential v z)
    (he : ¬ ∃ k : ℤ, ⟪z,u-v⟫ = k) (n : ι → ℕ) :
    pair μ R n F (fun x => star (G x)) = 0 := by
  let H := fun x => (jac R n x:ℂ) * F x * star (G x)
  have hc : Continuous H :=
    ((Complex.continuous_ofReal.comp (jac_limited _ _).1).mul hf.cont).mul hg.cont.star
  have hp (x y) (hy : y ∈ L) : H (x-y) = H x := by
    simp only [H,jac_periodic p n x y hy,hf.periods x y hy,hg.periods x y hy]
  have ht (x) : H (x+z) = H x * exponential (u-v) z := by
    dsimp only [H]
    rw [coweight_preserves hz,hu,hv,star_mul,exponential_sub]
    ring
  have ha := b.translate hc hp z
  simp only [ht,integral_mul_const] at ha
  by_contra hh
  exact he (exponential_eq_one.mp (mul_left_cancel₀ hh (ha.trans (mul_one _).symm)))

end Average

end
end PolarHeat.Harmonic
