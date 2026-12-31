/-
Local right inverses of metric covers are smooth in the two manifold models.
-/
import PolarHeat.CoverSmoothness

open Bundle Manifold Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E T : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [FiniteDimensional ℝ T] {X Y : Type} [MetricSpace X] [MetricSpace Y]
    [ChartedSpace E X] [ChartedSpace T Y]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,T) y)]
    (s : Symmetric E X) (u : Symmetric T Y)

local notation "I" => 𝓘(ℝ,E)
local notation "J" => 𝓘(ℝ,T)
include s u

open Metric

lemma LocalCover.local_section {p : X → Y} (c : LocalCover p) (y : Y) :
    ∃ f : Y → X, ContMDiffAt J I ∞ f y ∧ ∀ᶠ z in 𝓝 y, p (f z) = z := by
  haveI := s.manifold
  haveI := s.distance
  haveI := s.tensor
  haveI := u.manifold
  haveI := u.distance
  haveI := u.tensor
  obtain ⟨x,rfl⟩ := c.1 y
  let e := (c.2.1.isLocalHomeomorph.localInverseAt x).symm
  have hp : ⇑e = p := c.2.1.isLocalHomeomorph.localInverseAt_symm _
  have hx : x ∈ e.source := c.2.1.isLocalHomeomorph.self_mem_localInverseAt_target
  obtain ⟨r,hr,hd⟩ := c.2.2 x
  have hb := ball_mem_nhds x hr
  rw [← hp] at hd ⊢
  have hi := e.map_source hx
  have hh : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    have ht := (e.symm.continuousAt hi).tendsto
    rwa [e.left_inv hx] at ht
  have hg : ContMDiffAt 𝓘(ℝ,T) 𝓘(ℝ,E) ∞ e.symm (e x) := by
    apply smooth_local e.symm hi
    filter_upwards [hh hb,e.open_target.mem_nhds hi] with w hw hw'
    filter_upwards [hh hb,e.open_target.mem_nhds hi] with z hz hz'
    simpa only [e.right_inv hw',e.right_inv hz'] using (hd _ hz _ hw).symm
  refine ⟨e.symm,hg,?_⟩
  filter_upwards [e.open_target.mem_nhds hi] with z hz using e.right_inv hz

end
end PolarHeat.Riemann
