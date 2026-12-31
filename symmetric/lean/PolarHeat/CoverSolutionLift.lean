/-
Local metric preservation commutes with the ordinary Laplacian and hence with the solution operator for continuous data.
-/
import PolarHeat.CoverChartPullback
import PolarHeat.HeatComparison

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {Y : Type} [MetricSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ,F) ∞ Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,F) ∞ F (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]

open Geometry Change Set
namespace RiemannianCover

variable {p : X → Y} (c : RiemannianCover F E p) {x : X} {y : Y} {z : E}

include c

theorem pull_laplacian {u : Y → ℝ} (hu : Twice F u) (x : X) :
    ContDiffAt ℝ 2 (inChart E (u ∘ p) x) (chartAt E x x) ∧
      laplacian E (u ∘ p) x = laplacian F u (p x) := by
  have hz := at_center (p:=p) (E:=E) (F:=F) x
  have hg : inChart E (u ∘ p) x =ᶠ[𝓝 (chartAt E x x)]
      inChart F u (p x) ∘ coordinates E F p x (p x) := by
    filter_upwards [(c.domain x (p x)).mem_nhds hz] with z h
    exact congrArg u ((chartAt F (p x)).left_inv h.2).symm
  have hr := hu (p x)
  have hb := frame_resolves F (p x)
  rw [← center (E:=E) (F:=F) p x] at hb hr
  refine ⟨(hr.comp _ ((c.regular_chart hz).of_le (by decide))).congr_of_eventuallyEq hg,?_⟩
  have he := (c.metric_pull x).trace (frame_resolves E x) hb hr
  rw [center] at he
  rw [trace_at,trace_at,← he]
  have hd := hg.fderiv (𝕜 := ℝ)
  simp only [hess,hd.fderiv_eq,hg.fderiv_eq]

theorem pull_solution {u : ℝ → Y → ℝ} (h : Solution F u) :
    Solution E (fun t => u t ∘ p) where
  continuous := h.continuous.comp
    (continuous_fst.prodMk (c.2.1.continuous.comp continuous_snd)).continuousOn
    (fun _ hw => ⟨hw.1,Set.mem_univ _⟩)
  twice t ht x := (c.pull_laplacian (h.twice t ht) x).1
  equation t ht x := by
    rw [(c.pull_laplacian (h.twice t ht) x).2]
    exact h.equation t ht (p x)

end RiemannianCover
end
end PolarHeat.Riemann
