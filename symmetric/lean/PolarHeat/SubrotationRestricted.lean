/-
Restricted data of the compact subgroup with its actual period lattice.
-/
import PolarHeat.SubrotationJacobiFrame
import PolarHeat.SubrotationMetricDifferential
import PolarHeat.ManifoldList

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
variable {K : Subgroup (SO ι)}

namespace Subrotation
variable {r : Realizes S K}

open Riemann ChordAtlas

variable {X : Type} [MetricSpace X] [ChartedSpace S X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,S) x)]
    {a : X ≃ K}

open PDE Module
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {j : W →ₗᵢ[ℝ] S} {κ : Type} [Fintype κ] {P : κ → Factor W}
    {f : κ → Bool → S}

def Model.restricted (m : Model r a) (d : Planes j P f) (L : Submodule ℤ W)
    (hp : ∀ x, exp (j x).val = 1 ↔ x ∈ L) : Restricted S X P L where
  simple := d.simple
  nonzero := d.nonzero
  J := d.jacobi
  expo := a.symm ∘ expo r
  smooth := m.smooth_exp
  initial := m.initial
  rays := m.geodesic
  periods x := by
    change a.symm (expo r (j x)) = a.symm (expo r 0) ↔ _
    rw [expo_zero,a.symm.injective.eq_iff,← hp,← Subtype.val_inj,← Subtype.val_inj]
    rfl
  jacobi x v := by
    change ‖mfderiv 𝓘(ℝ,S) 𝓘(ℝ,S) (a.symm ∘ expo r) (j x) v‖^2 = d.jacobi.form x v
    rw [m.differential,d.formula]

end Subrotation

end
end PolarHeat.RotationGroup
