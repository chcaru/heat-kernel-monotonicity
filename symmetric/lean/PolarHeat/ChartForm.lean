/-
The pullback of the metric in a manifold chart varies smoothly as a bilinear form.
-/
import PolarHeat.GeodesicSpray
import PolarHeat.IntrinsicVolume
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]


open Geometry

variable [IsManifold 𝓘(ℝ,E) ∞ X]


omit [FiniteDimensional ℝ E] in
lemma push_smooth {f : E → X} {z : E} (h : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f z) (u : E) :
    ContMDiffAt 𝓘(ℝ,E) (𝓘(ℝ,E).tangent) ∞
      (fun y => (⟨f y,mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) f y u⟩ : TangentBundle 𝓘(ℝ,E) X)) z := by
  have hv : ContMDiffAt 𝓘(ℝ,E) (𝓘(ℝ,E).tangent) ∞
      (fun y => (⟨y,u⟩ : TangentBundle 𝓘(ℝ,E) E)) z := by
    let a : E → ModelProd E E := fun y => (y,u)
    have ha : ContMDiffAt 𝓘(ℝ,E) (𝓘(ℝ,E).tangent) ∞ a z := by
      rw [contMDiffAt_iff]
      exact ⟨continuousAt_id.prodMk continuousAt_const,
        (contDiffAt_id.prodMk contDiffAt_const).contDiffWithinAt⟩
    exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm _).comp z ha
  exact ContMDiffAt.clm_apply_of_inCoordinates
    (b₁ := id) (b₂ := f) (E₁ := TangentSpace 𝓘(ℝ,E)) (E₂ := TangentSpace 𝓘(ℝ,E))
    (ϕ := fun y => mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) f y)
    (h.mfderiv_const (by simp)) hv h


variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]


def chartForm (x : X) (z : E) : Form E :=
  let D := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E x).symm z
  (innerSL ℝ (E := TangentSpace 𝓘(ℝ,E) ((chartAt E x).symm z))).bilinearComp D D

omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E
  (fun x : X => TangentSpace 𝓘(ℝ,E) x)] [IsManifold 𝓘(ℝ,E) ∞ X] in
lemma chartForm_eq (x : X) (z u v : E) : chartForm x z u v = metric E x z u v := rfl

lemma chartForm_smooth (x : X) :
    ContDiffOn ℝ ∞ (chartForm x) (chartAt E x).target := by
  rw [contDiffOn_clm_apply]
  intro u
  rw [contDiffOn_clm_apply]
  intro v z hz
  have h : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E x).symm z :=
    contMDiffOn_chart_symm.contMDiffAt ((chartAt E x).open_target.mem_nhds hz)
  exact (contMDiffAt_iff_contDiffAt.mp
    (ContMDiffAt.inner_bundle (E := TangentSpace 𝓘(ℝ,E) (M := X)) (F := E)
      (b := (chartAt E x).symm) (IB := 𝓘(ℝ,E))
      (v := fun y => mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E x).symm y u)
      (w := fun y => mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E x).symm y v)
      (push_smooth h u) (push_smooth h v))).contDiffWithinAt

end
end PolarHeat.Riemann
