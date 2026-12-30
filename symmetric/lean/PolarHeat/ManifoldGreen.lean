/-
Self-adjointness of the intrinsic Laplacian by a smooth partition of unity on an arbitrary compact manifold.
-/
import PolarHeat.GreenAssembly
import PolarHeat.VolumeUnique
import Mathlib.Geometry.Manifold.PartitionOfUnity

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [IsManifold 𝓘(ℝ,E) ∞ X] {f u : X → ℝ} {p x : X} {z : E}
open Geometry

variable [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
open scoped ENNReal

variable [CompactSpace X]
namespace Volume
theorem Raw.green (h : Raw E μ) (hu : Twice E u) (hf : Twice E f) :
    (∫ y, u y * laplacian E f y - f y * laplacian E u y ∂μ) = 0 := by
  classical
  obtain ⟨s,hs⟩ := cover E (X := X)
  let U := fun i : s => (chartAt E i.val).source
  have hc : Set.univ ⊆ ⋃ i, U i := by
    intro x hx
    obtain ⟨i,hi,ha⟩ := Set.mem_iUnion₂.mp (hs hx)
    exact Set.mem_iUnion.mpr ⟨⟨i,hi⟩,ha⟩
  obtain ⟨b,hb⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,E) isClosed_univ U
    (fun i => (chartAt E i.val).open_source) hc
  let χ := fun i : s => fun x => b i x * u x
  have ht (i) : Twice E (χ i) :=
    twice_of_smooth (((b i).contMDiff.of_le (by decide)).mul hu.smooth)
  have hp (i) : ∃ p : X, tsupport (χ i) ⊆ (chartAt E p).source := by
    refine ⟨i.val,Set.Subset.trans ?_ (hb i)⟩
    exact closure_mono (Function.support_mul_subset_left _ _)
  have he : (fun x => ∑ i, χ i x) = u := by
    funext x
    have he := b.sum_eq_one (Set.mem_univ x)
    rw [finsum_eq_sum_of_fintype] at he
    simp only [χ,← Finset.sum_mul,he,one_mul]
  have hl := (h.glue_green hf Finset.univ χ ht hp).2
  rwa [he] at hl
end Volume
theorem ProbabilityVolume.green (h : ProbabilityVolume E μ) (hu : Twice E u) (hf : Twice E f) :
    (∫ y, u y * laplacian E f y ∂μ) = ∫ y, f y * laplacian E u y ∂μ := by
  haveI := h.1
  haveI : Nonempty X := by
    obtain ⟨x,-⟩ := MeasureTheory.nonempty_of_measure_ne_zero (μ := μ) (s := Set.univ) (by simp)
    exact ⟨x⟩
  obtain ⟨ν,hν⟩ := Volume.raw_exists E X
  rw [← sub_eq_zero,← integral_sub (f := fun y => u y * laplacian E f y)
    (g := fun y => f y * laplacian E u y)
    (Walk.int (hu.smooth.continuous.mul hf.continuous_laplacian) μ)
    (Walk.int (hf.smooth.continuous.mul hu.continuous_laplacian) μ)]
  rw [h.unique hν.probability,integral_smul_measure,hν.green hu hf,smul_zero]
end
end PolarHeat.Riemann
