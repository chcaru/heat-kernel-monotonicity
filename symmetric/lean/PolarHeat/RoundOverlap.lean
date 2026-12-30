/-
Smooth lifted pairs are smooth in every incident quotient chart, including overlaps.
-/
import PolarHeat.RoundPatch

open Filter Real Module Submodule
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Round
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {x y : UnitVec E} {a b : Pair E} {r ρ : ℝ}

variable {X : Type} [MetricSpace X] {p : Pair E → X}

namespace Frames
variable (s : Frames E F)

variable [FiniteDimensional ℝ E] (h : Projection r ρ p)

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {z : D} {c : D → Pair E}

theorem patch_smooth (hc : p (c z) ∈ (s.patch h a).source)
    (h₁ : ContDiffAt ℝ ∞ (fun u => (c u).1.val) z)
    (h₂ : ContDiffAt ℝ ∞ (fun u => (c u).2.val) z) :
    ContDiffAt ℝ ∞ (s.patch h a ∘ p ∘ c) z := by
  have hx := (s.patch_formula h hc).2
  have hc₁ : ContinuousAt (fun u => (c u).1) z :=
    Topology.IsEmbedding.subtypeVal.isInducing.continuousAt_iff.mpr h₁.continuousAt
  have hc₂ : ContinuousAt (fun u => (c u).2) z :=
    Topology.IsEmbedding.subtypeVal.isInducing.continuousAt_iff.mpr h₂.continuousAt
  have hv : ContinuousAt c z := hc₁.prodMk hc₂
  have he : s.patch h a ∘ p ∘ c =ᶠ[𝓝 z] s.recover r ρ a ∘ c := by
    filter_upwards [(h.continuous.continuousAt.comp hv).eventually
      ((s.patch h a).open_source.mem_nhds hc)] with u hu using (s.patch_formula h hu).1
  have hg₀ := (s.plane_smooth hx.1).comp z h₁
  have hk₀ := (s.plane_smooth hx.2).comp z h₂
  have hg : ContDiffAt ℝ ∞ (fun u => s.inverse r a.1 (c u).1.val) z :=
    contDiffAt_const.smul hg₀
  have hk : ContDiffAt ℝ ∞ (fun u => s.inverse ρ a.2 (c u).2.val) z :=
    contDiffAt_const.smul hk₀
  exact ((split F).symm.contDiff.contDiffAt.comp z (hg.prodMk hk)).congr_of_eventuallyEq he

omit [FiniteDimensional ℝ E] in
lemma pair_smooth (r ρ : ℝ) (a : Pair E) :
    ContDiff ℝ ∞ (fun z => (s.pair r ρ a z).1.val) ∧
    ContDiff ℝ ∞ (fun z => (s.pair r ρ a z).2.val) := by
  exact ⟨(s.smooth a.1).comp (contDiff_const.smul (split F).contDiff.fst),
    (s.smooth a.2).comp (contDiff_const.smul (split F).contDiff.snd)⟩
end Frames
end
end PolarHeat.Round
