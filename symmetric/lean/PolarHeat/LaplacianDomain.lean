/-
The continuous-function domain of the Laplacian for the compact Cauchy problem.
-/
import Mathlib.Geometry.Manifold.Algebra.Structures
import PolarHeat.SmoothLaplacian
import PolarHeat.ContinuousLaplacian

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Diffusion
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable (E X)

def domain : Submodule ℝ C(X,ℝ) where
  carrier := {f | Twice E (f : X → ℝ)}
  zero_mem' := twice_of_smooth contMDiff_const
  add_mem' hf hg := twice_of_smooth ((Twice.smooth hf).add (Twice.smooth hg))
  smul_mem' _ _ hf := twice_of_smooth (contMDiff_const.mul (Twice.smooth hf))

def generator : domain E X →ₗ[ℝ] C(X,ℝ) where
  toFun u := ⟨laplacian E u.val, Twice.continuous_laplacian u.property⟩
  map_add' u v := ContinuousMap.ext (laplacian_add (E := E) (f := u.val) (g := v.val)
    u.property v.property)
  map_smul' c u := ContinuousMap.ext (laplacian_smul (E := E) (f := u.val) u.property c)

def backward (h : ℝ) : domain E X →ₗ[ℝ] C(X,ℝ) :=
  (domain E X).subtype - h • generator E X

variable {E X}

theorem backward_apply (h : ℝ) (u : domain E X) (x : X) :
    backward E X h u x = u.val x - h * laplacian E u.val x := rfl

end
end PolarHeat.Riemann.Diffusion
