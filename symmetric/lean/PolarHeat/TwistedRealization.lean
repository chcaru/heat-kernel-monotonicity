/-
Construct a compact connected symmetric Riemannian manifold and its intrinsic presentation from the matrix data.
-/
import PolarHeat.TwistedRestricted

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

open Riemann PDE

theorem realization (r : Twist S) (hn : 1 < Fintype.card ι)
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {j : W →ₗᵢ[ℝ] S} {κ : Type} [Fintype κ] {Q : κ → Factor W} {F : κ → Submodule ℝ S}
    (d : Parts j Q F) (L : Submodule ℤ W) (hp : ∀ x, exp (j x).val = 1 ↔ x ∈ L) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : ChartedSpace S X)
      (_ : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,S) x)) (a : X ≃ r.Space),
      Model r a ∧ Symmetric S X ∧ ∃ q : Restricted S X Q L,
        ∀ x, read a (q.expo (q.J.axis x)) = exp (j x).val := by
  haveI := rotations_connected hn
  obtain ⟨X,_,_,_,a,m⟩ := exists_model r
  refine ⟨X,_,_,_,a,m,m.symmetric,m.restricted d L hp,fun x => ?_⟩
  exact Model.read_inv (r:=r) (a:=a) _

end Twist

end
end PolarHeat.RotationGroup
