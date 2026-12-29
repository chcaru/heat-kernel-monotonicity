/-
Metric volume on an individual chart and its formula on every Borel subset.
-/
import PolarHeat.IntrinsicVolume
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open scoped ENNReal

namespace Volume

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X]

lemma image_description {e : OpenPartialHomeomorph X E} {s : Set X} (hs : s ⊆ e.source) :
    e '' s = e.symm ⁻¹' s ∩ e.target := by
  ext t
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨by simpa only [Set.mem_preimage,e.left_inv (hs hx)] using hx,e.map_source (hs hx)⟩
  rintro ⟨h1,h2⟩
  exact ⟨_,h1,e.right_inv h2⟩

lemma measurable_image [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace X] [BorelSpace X]
    {e : OpenPartialHomeomorph X E} {s : Set X} (hm : MeasurableSet s) (hs : s ⊆ e.source) :
    MeasurableSet (e '' s) := by
  have hr := e.continuousOn_symm.restrict.measurable hm
  have hi := (MeasurableEmbedding.subtype_coe e.open_target.measurableSet).measurableSet_image' hr
  rw [image_description hs]
  convert hi using 1
  ext z
  exact ⟨fun h => ⟨⟨z,h.2⟩,h.1,rfl⟩,fun ⟨w,hw,h⟩ => h ▸ ⟨hw,w.property⟩⟩

end Volume

end
end PolarHeat.Riemann

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]


open scoped ENNReal
namespace Volume

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [MeasurableSpace X] [BorelSpace X]

def patch (x : X) : Measure X :=
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  let e := chartAt E x
  ((volume.withDensity fun z => ENNReal.ofReal (density E x z)).restrict e.target).map e.symm

lemma patch_apply {x : X} {s : Set X} (hm : MeasurableSet s)
    (hs : s ⊆ (chartAt E x).source) :
    patch E x s = letI := borel E
                  letI : BorelSpace E := ⟨rfl⟩
                  ∫⁻ t in chartAt E x '' s, ENNReal.ofReal (density E x t) := by
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  let e := chartAt E x
  have ha := e.continuousOn_symm.aemeasurable
    (μ := volume.withDensity (fun z => ENNReal.ofReal (density E x z)))
    e.open_target.measurableSet
  rw [patch,Measure.map_apply_of_aemeasurable ha hm,Measure.restrict_apply'
    e.open_target.measurableSet,← image_description hs,withDensity_apply _ (measurable_image hm hs)]

end Volume

end
end PolarHeat.Riemann
