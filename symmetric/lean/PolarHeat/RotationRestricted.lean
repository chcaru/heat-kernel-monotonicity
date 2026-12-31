/-
Construct the intrinsic restricted presentation of the rotation manifold from its elementary matrix frequencies and exponential periods.
-/
import PolarHeat.RotationJacobiFrame
import PolarHeat.RotationMetricDifferential
import PolarHeat.ManifoldList

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.RotationGroup
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance] euclidean
open NormedSpace MatrixFlow
variable {U V A B : Mat ι} {x y : SO ι} {u v : Alg ι}

open Riemann ChordAtlas

variable {X : Type} [MetricSpace X] [ChartedSpace (Alg ι) X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,Alg ι) x)]
    {a : X ≃ SO ι}

open PDE Module
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {j : W →ₗᵢ[ℝ] Alg ι} {κ : Type} [Fintype κ] {P : κ → Factor W}
    {f : κ → Bool → Alg ι}

set_option maxHeartbeats 600000 in
def Model.restricted (m : Model a) (d : Planes j P f) (L : Submodule ℤ W)
    (hp : ∀ x, exp (j x).val = 1 ↔ x ∈ L) : Restricted (Alg ι) X P L where
  simple := d.simple
  nonzero := d.nonzero
  J := d.jacobi
  expo := a.symm ∘ expo
  smooth := m.smooth_exp
  initial := m.initial
  rays := m.geodesic
  periods x := by
    change a.symm (expo (j x)) = a.symm (expo 0) ↔ _
    rw [exp_zero,a.symm.injective.eq_iff,← hp,← Subtype.val_inj]
    rfl
  jacobi x v := by
    change ‖mfderiv 𝓘(ℝ,Alg ι) 𝓘(ℝ,Alg ι) (a.symm ∘ expo) (j x) v‖^2 = d.jacobi.form x v
    rw [m.differential,d.formula]

end
end PolarHeat.RotationGroup
