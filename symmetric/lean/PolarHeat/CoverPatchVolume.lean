/-
Riemannian volume on a sheet agrees with the volume of its projection.
-/
import PolarHeat.CoverJacobian
import PolarHeat.VolumeOverlap
import PolarHeat.RawVolume

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {Y : Type} [MetricSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ,F) ∞ Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]

open Geometry Change Set
namespace RiemannianCover

variable {p : X → Y} (c : RiemannianCover F E p) {x : X} {y : Y} {z : E}

open Volume

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {α : Measure X} {β : Measure Y}

include c

theorem on_sheet (a : Raw E α) (b : Raw F β) {s : Set X} (hm : MeasurableSet s)
    (hn : MeasurableSet (p '' s)) (hp : InjOn p s)
    (hx : s ⊆ (chartAt E x).source) (hy : p '' s ⊆ (chartAt F y).source) :
    α s = β (p '' s) := by
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  letI := borel F
  letI : BorelSpace F := ⟨rfl⟩
  let P := coordinates E F p x y
  have hP : ∀ q ∈ s, P (chartAt E x q) = chartAt F y (p q) := by
    intro q hq
    simp only [P,coordinates,Function.comp_apply,(chartAt E x).left_inv (hx hq)]
  have ho : chartAt E x '' s ⊆ overlap E F p x y := by
    rintro _ ⟨q,hq,rfl⟩
    refine ⟨(chartAt E x).map_source (hx hq),?_⟩
    rw [Set.mem_preimage,Function.comp_apply,(chartAt E x).left_inv (hx hq)]
    exact hy ⟨q,hq,rfl⟩
  have hi : InjOn P (chartAt E x '' s) := by
    rintro _ ⟨q,hq,rfl⟩ _ ⟨r,hr,rfl⟩ he
    rw [hP q hq,hP r hr] at he
    exact congrArg _ (hp hq hr ((chartAt F y).injOn (hy ⟨q,hq,rfl⟩) (hy ⟨r,hr,rfl⟩) he))
  have he : P '' (chartAt E x '' s) = chartAt F y '' (p '' s) := by
    rw [Set.image_image,Set.image_image]
    exact Set.EqOn.image_eq hP
  rw [a x s hm hx,b y _ hn hy,patch_apply F hn hy,patch_apply E hm hx,← he]
  exact (c.jacobian (measurable_image hm hx) ho hi).symm

end RiemannianCover
end
end PolarHeat.Riemann
