/-
The metric components, volume density and connection in every quotient chart.
-/
import PolarHeat.TorusProjection
import PolarHeat.TorusTensor
import PolarHeat.IntrinsicLaplacian

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Torus
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Submodule ℤ E} [DiscreteTopology L]


variable [ChartedSpace E (Flat L)] {e g : OpenPartialHomeomorph (Flat L) E}
    {p : Flat L} {v : E}

namespace Atlas

variable [IsManifold 𝓘(ℝ,E) ∞ (Flat L)]

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
lemma chart_metric (h : Atlas L) (x : Flat L) {z : E} (hz : z ∈ (chartAt E x).target) (u v : E) :
    letI := h.tensor
    metric E x z u v = ⟪u,v⟫ := by
  letI := h.tensor
  have he : ⇑(chartAt E x).symm =ᶠ[𝓝 z] proj L := by
    filter_upwards [(chartAt E x).open_target.mem_nhds hz] with z ht
    exact h _ (chart_mem_atlas E x) ht
  unfold metric
  rw [he.mfderiv_eq,h.proj_deriv]
  rfl

lemma chart_density (h : Atlas L) (x : Flat L) {z : E} (hz : z ∈ (chartAt E x).target) :
    letI := h.tensor
    density E x z = 1 := by
  letI := h.tensor
  have he : gram E x z = 1 := by
    ext i j
    rw [gram,h.chart_metric x hz,Matrix.one_apply]
    exact orthonormal_iff_ite.mp (stdOrthonormalBasis ℝ E).orthonormal i j
  simp [density,he]

omit [FiniteDimensional ℝ E] in
lemma chart_connection (h : Atlas L) (x : Flat L) (u v : E) :
    letI := h.tensor
    connection E x u v = 0 := by
  letI := h.tensor
  have he (w : E) : (fun z => metric E x z u w) =ᶠ[𝓝 (chartAt E x x)] fun _ => ⟪u,w⟫ := by
    filter_upwards [(chartAt E x).open_target.mem_nhds ((chartAt E x).map_source
      (mem_chart_source E x))] with z hz
    exact h.chart_metric x hz u w
  simp [connection,(he v).fderiv_eq,(he u).fderiv_eq]

end Atlas
end
end PolarHeat.Riemann.Torus
