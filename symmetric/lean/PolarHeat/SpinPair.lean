/-
Matching maximal flats and opposite ambient heat behavior for Spin(8) and Spin(9).
-/
import PolarHeat.SpinHeatFlats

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

theorem spin_pair :
    ∃ (Y Z : Type) (_ : MetricSpace Y) (_ : MetricSpace Z)
      (_ : ChartedSpace (SpinTangent 0) Y) (_ : ChartedSpace (SpinTangent 1) Z)
      (_ : RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,SpinTangent 0) y))
      (_ : RiemannianBundle (fun z : Z => TangentSpace 𝓘(ℝ,SpinTangent 1) z))
      (_ : MeasurableSpace Y) (_ : BorelSpace Y) (_ : MeasurableSpace Z) (_ : BorelSpace Z)
      (μ : Measure Y) (ν : Measure Z) (K : ℝ → Y → Y → ℝ) (H : ℝ → Z → Z → ℝ),
      Spin 0 Y ∧ Spin 1 Z ∧ HeatKernel (SpinTangent 0) μ K ∧ HeatKernel (SpinTangent 1) ν H ∧
      Strict K ∧ {t | Good H t}.Finite ∧ FixedRise H ∧ AllFlats Y ∧ AllFlats Z ∧
      ∀ (S : Set Y) (T : Set Z), MaximalFlat S → MaximalFlat T → Nonempty (S ≃ᵢ T) := by
  obtain ⟨Y,g,c,t,b⟩ := spin_witness 0
  obtain ⟨Z,f,a,d,r⟩ := spin_witness 1
  letI := borel Y
  letI := borel Z
  haveI hy : BorelSpace Y := ⟨rfl⟩
  haveI hz : BorelSpace Z := ⟨rfl⟩
  obtain ⟨μ,K,h⟩ := b.heat.1
  obtain ⟨ν,H,j⟩ := r.heat.1
  obtain ⟨h₁,h₂⟩ := (r.heat.2 _ _ j).2 rfl
  obtain ⟨-,m,v,hv⟩ := b.flats
  obtain ⟨-,n,w,hw⟩ := r.flats
  refine ⟨Y,Z,g,f,c,a,t,d,borel Y,hy,borel Z,hz,μ,ν,K,H,b,r,h,j,(b.heat.2 _ _ h).1 rfl,
    h₁,h₂,m,n,fun S T hs ht => ?_⟩
  exact ⟨(hv S hs).some.trans (hw T ht).some.symm⟩

end
end PolarHeat.RotationGroup
