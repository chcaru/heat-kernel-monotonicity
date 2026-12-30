/-
Local logarithms detect inclusion of flats, so every full Cartan chart is maximal.
-/
import PolarHeat.MaximalFlatImage


open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H X : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {M : SymmetricPair T H} [MetricSpace X]

namespace Orbit

open Metric Set Riemann

variable (q : M.Orbit X) [FiniteDimensional ℝ T] {F G : Submodule ℝ T}
    {S : Set X}

theorem lift_near (d : q.Normal) (h : M.Flat F) (v : T) (hv : ‖v‖ < d.r)
    (he : q.exp v ∈ range (q.chart F)) : v ∈ F := by
  obtain ⟨u,hu⟩ := he
  obtain ⟨z,hz,hl⟩ := M.same_point h u v (by rw [← q.image,← q.image];exact congrArg q.b hu)
  have hi : ‖((u-z:F):T)‖ < d.r := hl.trans_lt hv
  have hh := congrArg q.b ((q.period h u z hz).trans hu)
  rw [chart,q.image,q.image] at hh
  have hk := congrArg d.L hh
  rw [(d.near _ hi).2.1,(d.near _ hv).2.1] at hk
  exact hk ▸ (u-z:F).property

theorem chart_inclusion (h : M.Flat G) (hi : range (q.chart F) ⊆ range (q.chart G)) :
    F ≤ G := by
  intro v hv
  obtain ⟨d⟩ := q.normal
  have hc : Continuous (fun t : ℝ => ‖t • v‖) := by fun_prop
  have hh : ∀ᶠ t : ℝ in 𝓝 0, ‖t • v‖ < d.r :=
    hc.continuousAt.eventually (gt_mem_nhds (by simpa using d.pos))
  obtain ⟨s,hs,hp⟩ := ((show ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s from self_mem_nhdsWithin).and
    (hh.filter_mono nhdsWithin_le_nhds)).exists
  have hm := q.lift_near d h _ hp (hi ⟨⟨s • v,F.smul_mem s hv⟩,rfl⟩)
  simpa only [inv_smul_smul₀ hs.ne'] using G.smul_mem s⁻¹ hm

theorem chart_maximal [CompactSpace X] (h : M.Flat F) : MaximalFlat (range (q.chart F)) := by
  refine ⟨q.chart_image h,fun U hu hi => ?_⟩
  obtain ⟨D,hd,hU⟩ := q.contained hu (hi ⟨0,q.zero⟩)
  have he := q.chart_inclusion hd (hi.trans hU)
  have hh : D ≤ F := fun v hv => h.central v (fun _ hw => hd.abelian v hv _ (he hw))
  rwa [le_antisymm he hh]
end Orbit
end SymmetricPair
end
end PolarHeat
