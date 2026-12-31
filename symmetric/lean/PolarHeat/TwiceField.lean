/-
Twice differentiable tangent sections and their coordinate representatives.
-/
import PolarHeat.ChartedFieldDifferentiable

open Bundle Manifold Filter VectorField
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace Levi

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]

variable {p q : X} {z : E} {Y Z : (x : X) → TangentSpace 𝓘(ℝ,E) x}

variable [FiniteDimensional ℝ E]

abbrev TwiceAt (Y : (x : X) → TangentSpace 𝓘(ℝ,E) x) (p : X) :=
  ContMDiffAt 𝓘(ℝ,E) (𝓘(ℝ,E).tangent) 2
    (fun x => (⟨x,Y x⟩ : TangentBundle 𝓘(ℝ,E) X)) p

theorem twice (h : TwiceAt Y p) : ContDiffAt ℝ 2 (coord p Y) (chartAt E p p) := by
  let a := chartAt E p p
  let C := chartAt E p
  have ht : a ∈ C.target := C.map_source (mem_chart_source _ _)
  have hy : TwiceAt Y (C.symm a) := by
    rw [show C.symm a = p from C.left_inv (mem_chart_source _ _)]
    exact h
  have hs : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ C.symm a :=
    contMDiffOn_chart_symm.contMDiffAt (C.open_target.mem_nhds ht)
  have hd := ContMDiffAt.mpullback_vectorField_preimage (V:=Y) hy hs (inv_chart p) (by decide)
  have hc := contMDiff_tangentBundleModelSpaceHomeomorph (I:=𝓘(ℝ,E)) (n:=2)
  have hh := (hc _).comp a hd
  rw [contMDiffAt_iff,modelWithCornersSelf_coe,Set.range_id,contDiffWithinAt_univ] at hh
  exact hh.2.snd

end Levi
end
end PolarHeat.Riemann
