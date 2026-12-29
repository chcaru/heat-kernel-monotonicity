/-
Bijective distance isometries preserve raw and normalized Riemannian volume.
-/
import PolarHeat.VolumeNormalization
import PolarHeat.VolumeUnique

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]


open Geometry

variable [IsManifold 𝓘(ℝ,E) ∞ X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open scoped unitInterval ENNReal
open Geometry.GeodesicFamily

variable [IsRiemannianManifold 𝓘(ℝ,E) X]
    {x : X} {U : E × E → C(I,E × E)} {L : E × E → E × E}

variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]


variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {Y : Type} [MetricSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ,F) ∞ Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]
    [IsRiemannianManifold 𝓘(ℝ,F) Y]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,F) ∞ F (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]


open Volume

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [CompactSpace X] {μ : Measure X} (F) (e : X ≃ᵢ Y)

theorem Volume.Raw.map (h : Raw E μ) : Raw F (μ.map e) := by
  intro y U hm hy
  have he := e.continuous.measurable
  have he' := e.symm.continuous.measurable
  obtain ⟨f,hf⟩ := cover (X := X) E
  have eq : e.symm ⁻¹' (e ⁻¹' U) = U := by
    ext t
    simp only [Set.mem_preimage,e.apply_symm_apply]
  have hw := Measure.map_apply (μ := patch F y) he' (hm.preimage he)
  rw [eq] at hw
  rw [Measure.map_apply he hm,← hw]
  apply local_to_global _ _ (fun i => (chartAt E i).open_source.measurableSet) f hf (hm.preimage he)
  intro i s hs hi hu
  have hs' : e '' s ⊆ (chartAt F y).source := (Set.image_subset_iff.mpr hu).trans hy
  have eq' : e.symm ⁻¹' s = e '' s := by
    ext t
    exact ⟨fun ht => ⟨_,ht,e.apply_symm_apply t⟩,
      fun ⟨z,hz,h⟩ => by rw [← h,Set.mem_preimage,e.symm_apply_apply]; exact hz⟩
  rw [Measure.map_apply he' hs,eq',h i s hs hi,Change.on_patch e hs hi hs']

variable [Nonempty X]

theorem ProbabilityVolume.map (h : ProbabilityVolume E μ) : ProbabilityVolume F (μ.map e) := by
  obtain ⟨ν,hν⟩ := raw_exists E X
  haveI : CompactSpace Y := e.toHomeomorph.compactSpace
  haveI : Nonempty Y := Nonempty.map e inferInstance
  have hr := (hν.map F e).probability
  rw [Measure.map_apply e.continuous.measurable MeasurableSet.univ,Set.preimage_univ] at hr
  rw [h.unique hν.probability,Measure.map_smul]
  exact hr

end
end PolarHeat.Riemann
