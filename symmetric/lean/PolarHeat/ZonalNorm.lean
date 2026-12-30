/-
The abstract tensor norm and orthogonality calculation applies to the actual Jacobi density.
-/
import PolarHeat.EvenZonalMean
import PolarHeat.SphereScale
import PolarHeat.ZonalCross

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Harmonic

open scoped ContDiff
namespace Spheres
variable {J : Fin (n+1) → ℕ}

variable {B : Fin (n+1) → ℕ} {T : (V → ℝ) →ₗ[ℝ] ℝ}

open MeasureTheory
variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {μ : Measure V} [IsProbabilityMeasure μ] {K : Set V} {N : ι → ℕ}
    {e d : ℝ} {F G : V → ℝ}

theorem tensor_norm (h : Weights r 0 s f R) (hs : 0 < s) (p : CentralForm R (even f))
    (a : Average (even f) μ K) (hn : Natural R N)
    (ht : ∀ F, Continuous F → T F = ∫ x, jac R N x * F x ∂μ)
    (hj : Aligned J) (hb : Aligned B) :
    T (tensor r s f J * tensor r s f B) = gram s J B * T 1 := by
  obtain ⟨U,hu,hv⟩ := extend h.toChart s T
  have hz : Vanishes r s f U := by
    intro A ha
    by_cases he : Aligned A
    · have hf := tensor_test h hs p.toSimple he (scale r s A)
      rw [hu _ hf.1,ht _ hf.2.1.continuous]
      exact a.mean_zero p hn hf (unscaled_pos h.positive hs ha).ne'
    exact hv _ he
  have h₁ := (aligned_periodic h.toChart hs).mpr hj
  have h₂ := (aligned_periodic h.toChart hs).mpr hb
  have hp : Periodic (even f) (tensor r s f J * tensor r s f B) := by
    intro x y hy
    rw [Pi.mul_apply,h₁ _ _ hy,h₂ _ _ hy];rfl
  rw [← hu _ hp,hz.gram_formula hs,hu 1 (fun _ _ _ => rfl)]

end Spheres
end
end PolarHeat.ClassicalType
