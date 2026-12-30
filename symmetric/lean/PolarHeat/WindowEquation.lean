/-
The transplanted cutoff expansion has the computed intrinsic heat residual everywhere.
-/
import PolarHeat.WindowPush
import PolarHeat.HeatTrial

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

variable {g : T → Form T} {U : Set T} {χ : T → ℝ}
    {f : ℝ → T → ℝ} {n : ℕ} {t : ℝ}

omit [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
lemma laplacian_congr {f j : X → ℝ} (h : f =ᶠ[𝓝 x] j) :
    laplacian E f x = laplacian E j x := by
  have hc := (chartAt E x).symm.continuousAt ((chartAt E x).map_source (mem_chart_source _ _))
  rw [← (chartAt E x).left_inv (mem_chart_source _ _)] at h
  have he : inChart E f x =ᶠ[𝓝 (chartAt E x x)] inChart E j x := hc.eventually h
  simp only [laplacian,second,(he.fderiv (𝕜 := ℝ)).fderiv_eq,he.fderiv_eq]

namespace Window

variable (w : Window E φ g U)
include w

theorem laplace (ha : a ∈ U) (hf : Twice E (push φ U f t)) :
    laplacian E (push φ U f t) (φ a) = delta g (f t) a := by
  have he : g =ᶠ[𝓝 a] induced E φ := w.domain.mem_nhds ha |>
    fun h => Filter.mem_of_superset h (fun _ hz => w.pull hz)
  rw [(w.regular ha).trace w.smooth w.normalized.smooth.contDiffAt he (hf (φ a))]
  apply delta_congr
  filter_upwards [w.domain.mem_nhds ha] with z hz using w.value hz f t

theorem equation (c : Truncation χ) (hs : tsupport χ ⊆ U) (n : ℕ) :
    Trial E (push φ U (cutoff g χ n)) (push φ U (defectTerm g χ n)) := by
  have hh := w.normalized
  have h₁ (s : ℝ) (y : T) (hy : y ∉ tsupport χ) : cutoff g χ n s y = 0 :=
    (cutoff_off (notMem_tsupport_iff_eventuallyEq.mp hy)).1
  have h₂ (s : ℝ) (y : T) (hy : y ∉ tsupport χ) : defectTerm g χ n s y = 0 :=
    (cutoff_off (notMem_tsupport_iff_eventuallyEq.mp hy)).2
  have hw (t) : Twice E (push φ U (cutoff g χ n) t) :=
    w.twice c hs h₁ ((c.smooth.mul ((leader_space t).mul (hh.approx_slice n t))).of_le
      (by decide))
  refine ⟨w.continuous c hs h₁ (fun _ ht y => (hh.cutoff_smooth c.smooth n ht y).continuousAt),
    w.continuous c hs h₂ (fun _ ht y => (hh.defect_smooth c.smooth n ht y).continuousAt),
    fun _ _ => hw _,?_⟩
  intro s hp y
  by_cases hy : y ∈ φ '' U
  · obtain ⟨a,ha,rfl⟩ := hy
    rw [w.laplace ha (hw s),w.value ha]
    simp_rw [w.value ha]
    exact hh.cutoff_equation c.smooth n (w.radial a ha) hp
  have he : push φ U (cutoff g χ n) s =ᶠ[𝓝 y] fun _ => 0 :=
    (w.off c h₁ hy hs).mono fun _ h => h s
  rw [laplacian_congr he,laplacian_const,(w.off c h₂ hy hs).self_of_nhds,zero_add]
  simp only [(w.off c h₁ hy hs).self_of_nhds]
  exact hasDerivAt_const _ _
end Window
end
end PolarHeat.Riemann
