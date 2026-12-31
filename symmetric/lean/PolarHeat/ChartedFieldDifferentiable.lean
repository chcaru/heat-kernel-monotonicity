/-
The coordinate representatives of differentiable tangent fields are differentiable in the model space.
-/
import PolarHeat.ChartedVectorField

open Bundle Manifold Filter VectorField
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace Levi

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]

variable {p q : X} {z : E} {Y Z : (x : X) → TangentSpace 𝓘(ℝ,E) x}

variable [FiniteDimensional ℝ E]

abbrev FieldAt (Y : (x : X) → TangentSpace 𝓘(ℝ,E) x) (p : X) :=
  MDifferentiableAt 𝓘(ℝ,E) (𝓘(ℝ,E).tangent)
    (fun x => (⟨x,Y x⟩ : TangentBundle 𝓘(ℝ,E) X)) p

theorem diff (h : FieldAt Y p) : DifferentiableAt ℝ (coord p Y) (chartAt E p p) := by
  let a := chartAt E p p
  let C := chartAt E p
  have ht : a ∈ C.target := C.map_source (mem_chart_source _ _)
  have hy : FieldAt Y (C.symm a) := by
    rw [show C.symm a = p from C.left_inv (mem_chart_source _ _)]
    exact h
  have hs : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ C.symm a :=
    contMDiffOn_chart_symm.contMDiffAt (C.open_target.mem_nhds ht)
  have hd := MDifferentiableAt.mpullback_vectorField (V:=Y) hy hs (inv_chart p) (by decide)
  have hc := (contMDiff_tangentBundleModelSpaceHomeomorph (I:=𝓘(ℝ,E))
    (n:=∞)).mdifferentiable (by simp)
  have hh := (hc _).comp a hd
  rw [mdifferentiableAt_iff,modelWithCornersSelf_coe,Set.range_id,differentiableWithinAt_univ] at hh
  exact hh.2.snd

end Levi
end
end PolarHeat.Riemann
