/-
Every horizontal exponential is a complete constant-speed Riemannian geodesic.
-/
import PolarHeat.TwistedReflections
import PolarHeat.TwistedExistence

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.RotationGroup
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance] euclidean
open NormedSpace MatrixFlow
variable {U V A B : Mat ι} {x y : SO ι} {u v : Alg ι}

variable {S : Submodule ℝ (Mat ι)} {C D : Mat ι}

attribute [local instance] rotations_topological
namespace Twist
variable {r : Twist S}

open Riemann ChordAtlas

variable {X : Type} [MetricSpace X] [ChartedSpace S X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,S) x)]
    {a : X ≃ r.Space}

namespace Model
variable (m : Model r a)
include m

theorem geodesic (v : S) : Geodesic ‖v‖ (fun t : ℝ => a.symm (travel r (t • v))) := by
  haveI := m.manifold
  haveI := m.distance
  haveI := m.tensor
  have hc : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,S) ∞ (fun t : ℝ => a.symm (travel r (t • v))) :=
    m.smooth_exp.comp (contMDiff_iff_contDiff.mpr (contDiff_id.smul contDiff_const))
  refine homogeneous hc.continuous m.symmetric (m.along v) ?_ (norm_nonneg _) ?_
  · intro t
    obtain ⟨s,hx,hy⟩ := m.reflects v t
    exact ⟨s,hx,by simpa using hy 0⟩
  have hd : HasDerivAt (read a ∘ fun t : ℝ => a.symm (travel r (t • v))) v.val 0 := by
    simp only [Function.comp_def,read_inv,exp_val]
    exact MatrixFlow.init v.val
  exact ray_limit m.toInduced hc hd

end Model

end Twist

end
end PolarHeat.RotationGroup
