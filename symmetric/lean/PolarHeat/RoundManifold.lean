/-
Smooth quotient atlas with the tangent pair as model space.
-/
import PolarHeat.RoundOverlap
import PolarHeat.AtlasDistance

open Filter Real Module Submodule
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Round
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {x y : UnitVec E} {a b : Pair E} {r ρ : ℝ}

variable {X : Type} [MetricSpace X] {p : Pair E → X}

open Bundle Manifold
open scoped Manifold
namespace Frames
variable (s : Frames E F)

variable [FiniteDimensional ℝ E] (h : Projection r ρ p)

def rep (h : Projection r ρ p) : X → Pair E := Function.surjInv h.onto

omit [FiniteDimensional ℝ E] in
lemma represents (h : Projection r ρ p) (z : X) : p (rep h z) = z :=
  Function.surjInv_eq h.onto z

abbrev atlasFor : ChartedSpace (Two F) X where
  atlas := Set.range (s.patch h)
  chartAt z := s.patch h (rep h z)
  mem_chart_source z := by simpa [represents] using (s.patch_center h (rep h z)).1
  chart_mem_atlas z := ⟨rep h z,rfl⟩

theorem manifold : letI := s.atlasFor h
    IsManifold 𝓘(ℝ,Two F) ∞ X := by
  letI := s.atlasFor h
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩ v hv
  exact (s.patch_smooth h (a := b) (z := v) (c := s.pair r ρ a) hv.1.2
    (s.pair_smooth r ρ a).1.contDiffAt (s.pair_smooth r ρ a).2.contDiffAt).contDiffWithinAt

lemma centered (z : X) : letI := s.atlasFor h
    chartAt (Two F) z z = 0 := by
  simpa [represents] using! (s.patch_center h (rep h z)).2

lemma lifted {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {z : D} {c : D → Pair E}
    (h₁ : ContDiffAt ℝ ∞ (fun u => (c u).1.val) z)
    (h₂ : ContDiffAt ℝ ∞ (fun u => (c u).2.val) z) :
    letI := s.atlasFor h
    ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,Two F) ∞ (p ∘ c) z := by
  letI := s.atlasFor h
  have hc : p (c z) ∈ (s.patch h (rep h (p (c z)))).source := mem_chart_source (Two F) _
  have he := s.patch_smooth h hc h₁ h₂
  rw [contMDiffAt_iff]
  have hc₁ : ContinuousAt (fun u => (c u).1) z :=
    Topology.IsEmbedding.subtypeVal.isInducing.continuousAt_iff.mpr h₁.continuousAt
  have hc₂ : ContinuousAt (fun u => (c u).2) z :=
    Topology.IsEmbedding.subtypeVal.isInducing.continuousAt_iff.mpr h₂.continuousAt
  exact ⟨h.continuous.continuousAt.comp (hc₁.prodMk hc₂),he.contDiffWithinAt⟩
end Frames
end
end PolarHeat.Round
