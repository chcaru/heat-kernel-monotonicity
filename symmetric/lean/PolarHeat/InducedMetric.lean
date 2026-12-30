/-
The tensor induced by a smooth map from an arbitrary Euclidean model is smooth.
-/
import PolarHeat.ChartForm

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [FiniteDimensional ℝ T] [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {φ : T → X} {a : T} {x : X}

open Geometry Metric

variable (E) in
def induced (φ : T → X) (a : T) : Form T :=
  let D := mfderiv 𝓘(ℝ,T) 𝓘(ℝ,E) φ a
  (innerSL ℝ (E := TangentSpace 𝓘(ℝ,E) (φ a))).bilinearComp D D

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ T]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
lemma induced_vector (h : ContMDiff 𝓘(ℝ,T) 𝓘(ℝ,E) ∞ φ) (u : T) :
    ContMDiff 𝓘(ℝ,T) (𝓘(ℝ,E).tangent) ∞
      (fun y => (⟨φ y,mfderiv 𝓘(ℝ,T) 𝓘(ℝ,E) φ y u⟩ : TangentBundle 𝓘(ℝ,E) X)) := by
  intro z
  have hv : ContMDiffAt 𝓘(ℝ,T) (𝓘(ℝ,T).tangent) ∞
      (fun y => (⟨y,u⟩ : TangentBundle 𝓘(ℝ,T) T)) z := by
    let e : T → ModelProd T T := fun y => (y,u)
    have ha : ContMDiffAt 𝓘(ℝ,T) (𝓘(ℝ,T).tangent) ∞ e z := by
      rw [contMDiffAt_iff]
      exact ⟨continuousAt_id.prodMk continuousAt_const,
        (contDiffAt_id.prodMk contDiffAt_const).contDiffWithinAt⟩
    exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm _).comp z ha
  exact ContMDiffAt.clm_apply_of_inCoordinates
    (b₁ := id) (b₂ := φ) (E₁ := TangentSpace 𝓘(ℝ,T)) (E₂ := TangentSpace 𝓘(ℝ,E))
    (ϕ := fun y => mfderiv 𝓘(ℝ,T) 𝓘(ℝ,E) φ y)
    ((h z).mfderiv_const (by simp)) hv (h z)

omit [FiniteDimensional ℝ E] in
theorem induced_smooth (h : ContMDiff 𝓘(ℝ,T) 𝓘(ℝ,E) ∞ φ) :
    ContDiff ℝ ∞ (induced E φ) := by
  rw [← contDiffOn_univ,contDiffOn_clm_apply]
  intro u
  rw [contDiffOn_clm_apply]
  intro v z _
  exact (contMDiffAt_iff_contDiffAt.mp
    (ContMDiffAt.inner_bundle (E := TangentSpace 𝓘(ℝ,E) (M := X)) (F := E)
      (b := φ) (IB := 𝓘(ℝ,E))
      (v := fun y => mfderiv 𝓘(ℝ,T) 𝓘(ℝ,E) φ y u)
      (w := fun y => mfderiv 𝓘(ℝ,T) 𝓘(ℝ,E) φ y v)
      (induced_vector h u z) (induced_vector h v z))).contDiffWithinAt
end
end PolarHeat.Riemann
