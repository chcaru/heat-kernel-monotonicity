/-
All the maximal flats are isometric to the same D4 torus with strictly decreasing intrinsic heat. The ambient kernels make opposite choices.
-/
import PolarHeat.SpinWitness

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
variable {Y : Type} [MetricSpace Y] [ChartedSpace (SpinTangent k) Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,SpinTangent k) y)]

theorem Spin.flats [Subsingleton (Fin k)] (b : Spin k Y) :
    Nonempty (Restricted (SpinTangent k) Y (factors 3 k) checker) ∧ AllFlats Y ∧
      ∃ _ : DiscreteTopology checker, ∀ S : Set Y,
        MaximalFlat S → Nonempty (S ≃ᵢ Flat checker) := by
  obtain ⟨X,_,_,_,a,_,p,m,u,h,c,-⟩ := b
  obtain ⟨q⟩ := m.spin le_rfl u c.metric
  obtain ⟨v,-,-,g⟩ := q.tori u
  exact ⟨⟨q⟩,q.flat_order u checker_list,v,g⟩

theorem Spin.heat [Subsingleton (Fin k)] (b : Spin k Y)
    [MeasurableSpace Y] [BorelSpace Y] :
    (∃ (μ : Measure Y) (K : ℝ → Y → Y → ℝ), HeatKernel (SpinTangent k) μ K) ∧
    ∀ (μ : Measure Y) (K : ℝ → Y → Y → ℝ), HeatKernel (SpinTangent k) μ K →
      (k = 0 → Strict K) ∧ (k = 1 → {t | Good K t}.Finite ∧ FixedRise K) := by
  obtain ⟨X,_,_,_,a,_,p,m,u,h,c,-⟩ := b
  refine ⟨u.kernel.1, fun _ _ d => ?_⟩
  have g := m.spin_heat le_rfl u c.metric d
  exact ⟨fun e => (g.1.out 2 1).mp (And.intro (rfl : (3:ℕ) = 3) e),fun e => g.2 (by simp [e])⟩

end
end PolarHeat.RotationGroup
