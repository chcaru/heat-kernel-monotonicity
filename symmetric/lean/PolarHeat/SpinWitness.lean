/-
A Lie group model of Spin(8+k) by its defining universal covering projection. Construct both models from the matrices.
-/
import PolarHeat.SpinGroup
import PolarHeat.D4Periods

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.RotationGroup
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance] euclidean
open NormedSpace MatrixFlow
variable {U V A B : Mat ι} {x y : SO ι} {u v : Alg ι}

open PDE ClassicalType
variable {n k : ℕ} {i j : Fin (n+1)}

open Riemann MeasureTheory
abbrev SpinTangent (k : ℕ) := Alg (Row 3 k)

def Spin (k : ℕ) (Y : Type) [MetricSpace Y] [ChartedSpace (SpinTangent k) Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,SpinTangent k) y)] : Prop :=
  ∃ (X : Type) (_ : MetricSpace X) (_ : ChartedSpace (SpinTangent k) X)
    (_ : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,SpinTangent k) x))
    (a : X ≃ SO (Row 3 k)) (_ : Group Y) (p : Y →* SO (Row 3 k)),
    Model a ∧ Riemann.Symmetric (SpinTangent k) Y ∧ SimplyConnectedSpace Y ∧
    SmoothCover (SpinTangent k) (a.symm ∘ p) ∧ LieGroup 𝓘(ℝ,SpinTangent k) ∞ Y ∧
    (∀ x : Y, Isometry (fun y => x * y)) ∧ (∀ x : Y, Isometry (fun y => y * x)) ∧
    ∀ A, Nonempty (Bool ≃ {y // p y = A})

theorem spin_witness (k : ℕ) [Subsingleton (Fin k)] :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : ChartedSpace (SpinTangent k) Y)
      (_ : RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,SpinTangent k) y)), Spin k Y := by
  obtain ⟨X,g,u,b,a,m⟩ := exists_model (ι := Row 3 k) (by rw [row_card];omega)
  obtain ⟨Y,w,r,t,s,p,h⟩ := m.spin_group le_rfl
  exact ⟨Y,w,r,t,X,g,u,b,a,s,p,m,h⟩

end
end PolarHeat.RotationGroup
