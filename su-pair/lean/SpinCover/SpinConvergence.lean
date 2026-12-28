/-
Uniform convergence at positive time and passage to derivatives along every lifted subgroup.
-/
import SpinCover.SpinCauchy

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.Spin
noncomputable section

open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped ComplexConjugate InnerProductSpace
open MeasureTheory

variable {n m k : ℕ} {a : Frame n} {X Y : Tangent n} {g x z : GroupEl n}
  {f h : Space n} {u v : ℝ → Space n} {t s : ℝ}

namespace Stable

variable {W : Sequence n} (p : Stable a W) (hn : 2 ≤ n) (he : Even n)
include p hn he

theorem tendsto (ht : 0 < t) : Tendsto (fun i => W i t) atTop (𝓝 (limit W t)) := by
  have hh : CauchySeq (fun i => W i t) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N,hN⟩ := p.uniform_tail hn he ht ε hε
    exact ⟨N,fun i hi => hN N le_rfl i hi t le_rfl⟩
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hh
  rwa [limit,hx.limUnder_eq]

theorem uniform (hs : 0 < s) : TendstoUniformlyOn W (limit W) atTop (Set.Ioi s) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N,hN⟩ := p.uniform_tail hn he hs _ (half_pos hε)
  filter_upwards [eventually_ge_atTop N] with m hm
  intro t ht
  have h := p.tendsto hn he (lt_trans hs ht)
  apply lt_of_le_of_lt _ (half_lt_self hε)
  exact le_of_tendsto (h.dist tendsto_const_nhds)
    ((eventually_ge_atTop m).mono fun k hk => (hN m hm k hk t (le_of_lt ht)).le)

theorem continuity (ht : 0 < t) : ContinuousAt (limit W) t :=
  ((p.uniform hn he (half_pos ht)).continuousOn
    (Eventually.of_forall fun i => (p.flow i).cont.continuousOn).frequently).continuousAt
    (lt_mem_nhds (half_lt_self ht))

theorem spatial (ht : 0 < t) (X : Tangent n) :
    HasField (limit W t) X (limit (fun m t => field X (W m t)) t) := by
  let W' : Sequence n := fun m t => field X (W m t)
  have hq : Stable a W' := p.diff (by omega) he X
  intro g s
  have hu : TendstoUniformlyOn (fun i y => W' i t (g * move X y))
      (fun y => limit W' t (g * move X y)) atTop Set.univ := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp (hq.tendsto hn he ht) ε hε] with i hi
    intro y _
    rw [dist_comm]
    exact (ContinuousMap.dist_apply_le_dist _).trans_lt hi
  refine hasDerivAt_of_tendstoUniformlyOn (f := fun i y => W i t (g * move X y))
    isOpen_univ hu (Eventually.of_forall fun i y _ => tower_field ((p.flow i).mem t) X g y)
      (fun y _ => ?_) (Set.mem_univ s)
  exact (p.tendsto hn he ht).eval tendsto_const_nhds

theorem field_limit (ht : 0 < t) (X : Tangent n) :
    field X (limit W t) = limit (fun m t => field X (W m t)) t :=
  (p.spatial hn he ht X).eq

theorem twice (ht : 0 < t) : Twice (limit W t) := by
  intro X
  rw [p.field_limit hn he ht X]
  refine ⟨p.spatial hn he ht X,fun Y => ?_⟩
  have h := (p.diff (by omega) he X).spatial hn he ht Y
  rw [h.eq]
  exact h

end Stable
end
end HeatKernel.Spin
