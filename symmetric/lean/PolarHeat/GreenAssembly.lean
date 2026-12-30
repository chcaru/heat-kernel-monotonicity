/-
Add coordinate integration identities over a finite cover.
-/
import PolarHeat.PatchGreen
import PolarHeat.LaplacianLinear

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
theorem Raw.local_green (h : Raw E μ) (hu : Twice E u) (hf : Twice E f)
    (hp : tsupport u ⊆ (chartAt E p).source) :
    (∫ y, u y * laplacian E f y - f y * laplacian E u y ∂μ) = 0 := by
  refine (h.integral_patch (f := fun y => u y * laplacian E f y - f y * laplacian E u y)
    p ?_).trans (patch_green hu hf (.of_compactSpace _) hp)
  intro y hy
  have hz : y ∉ tsupport u := fun h => hy (hp h)
  rw [(notMem_tsupport_iff_eventuallyEq.mp hz).self_of_nhds,hu.vanish_laplace hz]
  simp

theorem Raw.glue_green (h : Raw E μ) (hf : Twice E f) {ι : Type} (s : Finset ι)
    (χ : ι → X → ℝ) (hc : ∀ i, Twice E (χ i))
    (hp : ∀ i, ∃ p : X, tsupport (χ i) ⊆ (chartAt E p).source) :
    let v (x : X) := ∑ i ∈ s, χ i x
    Twice E v ∧ (∫ y, v y * laplacian E f y - f y * laplacian E v y ∂μ) = 0 := by
  classical
  haveI := h.locally_finite
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,laplacian_const,mul_zero,zero_mul,sub_zero,integral_zero]
    exact ⟨fun _ => contDiffAt_const,trivial⟩
  | @insert i s hn ih =>
    let v (y : X) := ∑ j ∈ s, χ j y
    let w := χ i
    have hd : Twice E v := ih.1
    have hw : Twice E w := hc i
    have ha : Twice E (fun y => w y + v y) := fun x => (hw x).add (hd x)
    have hl (y) : laplacian E (fun y => w y + v y) y = laplacian E w y + laplacian E v y := by
      have he := laplacian_sub ha hd y
      simp only [add_sub_cancel_right] at he
      exact (eq_sub_iff_add_eq.mp he).symm
    have hi {a : X → ℝ} (h : Twice E a) :
        Integrable (fun y => a y * laplacian E f y - f y * laplacian E a y) μ :=
      ((h.smooth.continuous.mul hf.continuous_laplacian).sub
        (hf.smooth.continuous.mul h.continuous_laplacian)).integrable_of_hasCompactSupport
          (.of_compactSpace _)
    simp only [Finset.sum_insert hn]
    refine ⟨ha,?_⟩
    obtain ⟨p,hp⟩ := hp i
    rw [← show (∫ y, w y * laplacian E f y - f y * laplacian E w y ∂μ) +
        (∫ y, v y * laplacian E f y - f y * laplacian E v y ∂μ) = 0
      from (congrArg₂ (·+·) (h.local_green hw hf hp) ih.2).trans (zero_add _),
      ← integral_add (hi hw) (hi hd)]
    apply integral_congr_ae
    filter_upwards with y
    change (w y + v y) * laplacian E f y - f y * laplacian E (fun a => w a + v a) y = _
    rw [hl]
    ring
end Volume
end
end PolarHeat.Riemann
