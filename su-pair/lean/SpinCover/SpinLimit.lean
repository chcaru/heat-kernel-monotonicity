/-
The uniform limit is a classical solution of the heat equation at every positive time.
-/
import SpinCover.SpinConvergence

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.Spin
noncomputable section

open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped ComplexConjugate InnerProductSpace
open MeasureTheory

variable {n m k : ℕ} {a : Frame n} {X Y : Tangent n} {g x z : GroupEl n}
  {f h : Space n} {u v : ℝ → Space n} {t s : ℝ}

theorem uniform_sum {ι : Type} (I : Finset ι) (Y : ι → Sequence n) (V : ι → ℝ → Space n)
    (h : ∀ i, TendstoUniformlyOn (Y i) (V i) atTop (Set.Ioi s)) :
    TendstoUniformlyOn (fun m t => ∑ i ∈ I, Y i m t) (fun t => ∑ i ∈ I, V i t)
      atTop (Set.Ioi s) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact Metric.tendstoUniformlyOn_iff.mpr fun ε he => Eventually.of_forall
      fun _ _ _ => by simpa using he
  | @insert i I hi ih =>
    simp only [sum_insert hi]
    exact (h i).add ih

namespace Stable

variable {W : Sequence n} (p : Stable a W) (hn : 2 ≤ n) (he : Even n)
include p hn he

theorem laplacian (hs : 0 < s) :
    TendstoUniformlyOn (fun i t => a.lap (W i t)) (fun t => a.lap (limit W t))
      atTop (Set.Ioi s) := by
  refine uniform_sum _ (fun i m t => field (a.V i) (field (a.V i) (W m t)))
    (fun i t => field (a.V i) (field (a.V i) (limit W t))) (fun i => ?_)
  have d := p.diff (by omega) he (a.V i)
  refine ((d.diff (by omega) he (a.V i)).uniform hn he hs).congr_right ?_
  intro r hr
  have ht := lt_trans hs hr
  dsimp only
  rw [p.field_limit hn he ht,d.field_limit hn he ht]

theorem lap_cont (ht : 0 < t) : ContinuousAt (fun r => a.lap (limit W r)) t :=
  ((p.laplacian hn he (half_pos ht)).continuousOn
    (Eventually.of_forall fun i => (p.flow i).lap_cont.continuousOn).frequently).continuousAt
    (lt_mem_nhds (half_lt_self ht))

theorem derivative (ht : 0 < t) : HasDerivAt (limit W) (a.lap (limit W t)) t :=
  hasDerivAt_of_tendstoUniformlyOn (f:=W) isOpen_Ioi (p.laplacian hn he (half_pos ht))
    (Eventually.of_forall fun i r _ => (p.flow i).deriv r)
    (fun _ hr => p.tendsto hn he (lt_trans (half_pos ht) hr)) (half_lt_self ht)

theorem solution : Solution a (limit W) := by
  refine ⟨fun _ ht => p.twice hn he ht,?_,?_,?_⟩
  · exact fun t ht g => ((p.continuity hn he ht).comp (x:=(t,g)) (f:=Prod.fst) continuousAt_fst).eval continuousAt_snd
  · exact fun t ht g => ((p.lap_cont hn he ht).comp (x:=(t,g)) (f:=Prod.fst) continuousAt_fst).eval continuousAt_snd
  intro t ht g
  exact (ContinuousMap.evalCLM ℝ g).hasFDerivAt.comp_hasDerivAt t (p.derivative hn he ht)

end Stable
end
end HeatKernel.Spin
