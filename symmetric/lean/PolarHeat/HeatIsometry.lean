/-
Classical heat and Riemannian probability volume are invariant under distance isometries.
-/
import PolarHeat.LaplacianIsometry
import PolarHeat.VolumeIsometry
import PolarHeat.HeatIdentify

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


variable (F) (e : X ≃ᵢ Y)

theorem Solution.map {u : ℝ → X → ℝ} (h : Solution E u) :
    Solution F (fun t y => u t (e.symm y)) where
  continuous := h.continuous.comp
    (f := fun p : ℝ × Y => (p.1,e.symm p.2))
    (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)).continuousOn
    (fun _ hp => ⟨hp.1,Set.mem_univ _⟩)
  twice t ht := Change.twice F E e.symm (h.twice t ht)
  equation t ht y := by
    change HasDerivAt _ (laplacian F (u t ∘ e.symm) y) t
    rw [Change.laplace F E e.symm y (h.twice t ht)]
    exact h.equation t ht (e.symm y)

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [CompactSpace X] [Nonempty X] {μ : Measure X} {K : ℝ → X → X → ℝ}

theorem HeatKernel.map (h : HeatKernel E μ K) :
    HeatKernel F (μ.map e) (fun t y z => K t (e.symm y) (e.symm z)) where
  volume := h.volume.map F e
  continuous t ht := (h.continuous t ht).comp
    ((e.symm.continuous.comp continuous_fst).prodMk (e.symm.continuous.comp continuous_snd))
  solves f hf := by
    have hm : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
    have he : action (μ.map e) (fun t y z => K t (e.symm y) (e.symm z)) f =
        fun t y => action μ K (f ∘ e) t (e.symm y) := by
      funext t y
      simp only [action,hm.integral_map,e.symm_apply_apply,Function.comp_apply,e.apply_symm_apply]
    rw [he]
    exact (h.solves _ (hf.comp e.continuous)).map F e

theorem HeatKernel.invariant [CompactSpace Y] {ν : Measure Y} {L : ℝ → Y → Y → ℝ}
    (h : HeatKernel E μ K) (k : HeatKernel F ν L) :
    μ.map e = ν ∧ ∀ t, 0 < t → ∀ x y, K t x y = L t (e x) (e y) := by
  obtain ⟨hm,he⟩ := (h.map F e).identify k
  refine ⟨hm,fun t ht x y => ?_⟩
  simp only [← he t ht,e.symm_apply_apply]

end
end PolarHeat.Riemann
