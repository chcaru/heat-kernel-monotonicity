/-
Uniform small displacement of transvections, by compactness alone.
-/
import PolarHeat.CentralSquares

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {X : Type} [MetricSpace X] {S : Symmetries X}
    {L : Submodule ℤ V} {M : LocalFlats X L} {a : X} {f : V → X}


namespace Transvection
variable (T : Transvection M)

omit [InnerProductSpace ℝ V] in
lemma continuous : Continuous T.chart := by
  apply Metric.continuous_iff.mpr
  intro x ε he
  refine ⟨min ε M.r,lt_min he M.positive,fun y h => ?_⟩
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h
  rwa [LocalFlats.localMetric T.mem _ _ h₂]

lemma motion (y : X) : Continuous fun v => T.shift v y := by
  exact (T.S.varies (T.rev 0 y)).comp
    (T.continuous.comp (continuous_const.smul continuous_id))

theorem uniform [CompactSpace X] {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ v in 𝓝 (0:V),∀ y : X, dist (T.shift v y) y < ε := by
  suffices ∀ᶠ v in 𝓝 (0:V),∀ y ∈ Set.univ, dist (T.shift v y) y < ε from
    this.mono fun v h y => h y trivial
  apply isCompact_univ.eventually_forall_of_forall_eventually
  intro y _
  have h : Continuous fun z : V × X => dist (T.shift z.1 y) y + 2*dist z.2 y :=
    (((T.motion y).comp continuous_fst).dist continuous_const).add (by fun_prop)
  have h0 : dist (T.shift 0 y) y + 2*dist y y < ε := by simpa [T.identity] using he
  filter_upwards [(h.tendsto (0,y)).eventually (gt_mem_nhds h0)] with z hz
  change dist (T.shift z.1 y) y + 2*dist z.2 y < ε at hz
  have hh := dist_triangle (T.shift z.1 z.2) (T.shift z.1 y) z.2
  rw [(T.shift z.1).dist_eq] at hh
  linarith [dist_triangle (T.shift z.1 y) y z.2,dist_comm y z.2]

end Transvection
end
end PolarHeat
