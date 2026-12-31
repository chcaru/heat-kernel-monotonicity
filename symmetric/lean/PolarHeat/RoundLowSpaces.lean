/-
Finite-dimensional spaces of linear and centered quadratic functions on the sphere.
-/
import Mathlib.RingTheory.Finiteness.Subalgebra
import PolarHeat.RoundTraceSubtraction

open MeasureTheory Metric Finset Filter Module
open scoped RealInnerProductSpace Topology ContDiff

namespace PolarHeat.Round.Harmonics
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {u v w : V}

def oneSpace (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    Submodule ℝ C(S V,ℝ) := LinearMap.range Xc

def twoSpace (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    Submodule ℝ C(S V,ℝ) := Submodule.span ℝ (Set.range Qc)

instance finite_one : Module.Finite ℝ ↥(oneSpace V) :=
  LinearMap.finiteDimensional_range Xc

omit [MeasurableSpace V] [BorelSpace V] in
lemma two_le : twoSpace V ≤ oneSpace V * oneSpace V := by
  let P := oneSpace V * oneSpace V
  have hu (x : V) : Xc x ^ 2 ∈ P := by
    rw [sq]
    exact Submodule.mul_mem_mul (LinearMap.mem_range_self Xc x) (LinearMap.mem_range_self Xc x)
  have he : (1 : C(S V,ℝ)) ∈ P := by
    rw [← norm_sum]
    exact P.sum_mem (fun _ _ => hu _)
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  exact P.sub_mem (P.smul_mem _ (hu x)) (P.smul_mem _ he)

instance finite_two : Module.Finite ℝ ↥(twoSpace V) := by
  have hu : (oneSpace V).FG := by
    rw [oneSpace,LinearMap.range_eq_map]
    exact Module.Finite.fg_top.map _
  haveI := Module.Finite.of_fg (hu.mul hu)
  exact Module.Finite.of_injective _ (Submodule.inclusion_injective two_le)

end
end PolarHeat.Round.Harmonics
