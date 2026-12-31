/-
Every realization has dimension 133 and exhibits the finite-exception and fixed-geodesic failure.
-/
import PolarHeat.SevenDimension
import PolarHeat.IntrinsicExceptionalTests
import PolarHeat.ConnectedIrreducible
import PolarHeat.SymmetricKernel

open Finset Real Filter Bundle Manifold
open scoped ContDiff Manifold
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Seven
noncomputable section

open Exceptional
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a : Fin 7 → V} {x y z u v : V} {i j : Fin 7}

open Matrix RotationGroup
open scoped Matrix.Norms.Frobenius Classical
attribute [local instance] RotationGroup.euclidean

open Riemann MeasureTheory
variable [FiniteDimensional ℝ V] {L : Submodule ℤ V}
    {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
    {Y : Type} [MetricSpace Y] [ChartedSpace T Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,T) y)]

def Fails (T : Type) [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
    (Y : Type) [MetricSpace Y] [ChartedSpace T Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,T) y)] : Prop :=
  ∀ [MeasurableSpace Y] [BorelSpace Y],
    (∃ (μ : Measure Y) (K : ℝ → Y → Y → ℝ), HeatKernel T μ K) ∧
    ∀ (μ : Measure Y) (K : ℝ → Y → Y → ℝ), HeatKernel T μ K →
      {t | Good K t}.Finite ∧ FixedRise K

theorem heat (g : Diagram 1 a) (s : Symmetric T Y)
    (q : Riemann.Restricted T Y (frequencies a) L) :
    Module.finrank ℝ T = 133 ∧ Irreducible Y ∧ Fails T Y := by
  refine ⟨?_,q.irreducible s (connected g),fun [_] [_] => ⟨s.kernel.1,fun _ _ k =>
    q.exceptional_classification s k .seven (scaled_diagram g) (restricted g)⟩⟩
  have h := q.half_dimension
  simp only [Riemann.exponent,rank g,frequencies,sum_const,card_univ,positive_card,
    nsmul_eq_mul] at h
  have he : (Module.finrank ℝ T : ℝ) = 133 := by linarith
  exact_mod_cast he

end
end PolarHeat.Seven
