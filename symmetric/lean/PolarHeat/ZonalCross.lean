/-
Green's identity separates the pole projection at all different levels.
-/
import PolarHeat.ZonalEigen
import PolarHeat.NormalizedMoments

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

theorem cross_zero (a : Average L μ K) (p : CentralForm R L) (hn : Natural R N)
    (hf : Test L R e F) (hg : Test L R d G) (he : rate e ≠ rate d) :
    (∫ x, jac R N x * F x * G x ∂μ) = 0 := by
  apply (mul_eq_zero.mp (show (rate e - rate d) * (∫ x, jac R N x * F x * G x ∂μ) = 0
    from ?_)).resolve_left (sub_ne_zero.mpr he)
  rw [← integral_const_mul,← a.green p hn hf.1 hg.1 hf.2.1 hg.2.1]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  by_cases hx : Free R x
  · rw [hf.2.2 x hx,hg.2.2 x hx]
    ring
  simp [jac_zero p hn hx]

end Spheres
end
end PolarHeat.ClassicalType
