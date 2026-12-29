/-
A unique nearest representative stays minimizing slightly beyond
the endpoint. This is the off-cut condition in the heat estimates.
-/
import PolarHeat.ManyPaths

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {X : Type*} [MetricSpace X] {L : Submodule ℤ V} {f : V → X} {a : X}

open Bridge

def ExtendsPast (a b : X) := ∃ γ, Segment γ ∧ γ 0 = a ∧
  ∃ t ∈ Set.Ioo (0:ℝ) 1, γ t = b

variable [FiniteDimensional ℝ V] [DiscreteTopology L] {x : V}

lemma Single.open_cell {w : V} (h : Single L x) (hw : Nearest L x w) :
    ∀ᶠ y in 𝓝 (x-w), InCell L y := by
  have hc : Tendsto (fun y => y + w) (𝓝 (x-w)) (𝓝 x) := by
    simpa using! (continuous_id.add continuous_const :
      Continuous (fun y => y + w)).tendsto (x-w)
  filter_upwards [hc.eventually (Nearest.local L x)] with y hy
  obtain ⟨u,hu⟩ := exists_nearest L (y+w)
  have he := h.unique (hy _ hu) hw
  subst u
  simpa using hu.translate

lemma Single.more {w : V} (h : Single L x) (hw : Nearest L x w) :
    ∃ s : ℝ, 1 < s ∧ InCell L (s • (x-w)) := by
  have ht : Tendsto (fun s : ℝ => s • (x-w)) (𝓝[>] 1) (𝓝 (x-w)) := by
    simpa using! ((continuous_id.smul continuous_const :
      Continuous (fun s : ℝ => s • (x-w))).tendsto 1).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 1))
  exact ((show ∀ᶠ s : ℝ in 𝓝[>] 1, 1 < s from self_mem_nhdsWithin).and
    (ht.eventually (h.open_cell hw))).exists

variable {M : LocalFlats X L}

theorem LocalFlats.off_cut (hf : f ∈ M.charts a) (h : Single L x) :
    ExtendsPast a (f x) := by
  obtain ⟨w,hw⟩ := exists_nearest L x
  obtain ⟨s,hs,hm⟩ := h.more hw
  have hp := zero_lt_one.trans hs
  refine ⟨_,M.segment hf hm,by simp [M.center _ _ hf],s⁻¹,
    ⟨inv_pos.mpr hp, inv_lt_one_of_one_lt₀ hs⟩,?_⟩
  rw [inv_smul_smul₀ hp.ne',M.period _ _ hf _ _ hw.1]
end
end PolarHeat
