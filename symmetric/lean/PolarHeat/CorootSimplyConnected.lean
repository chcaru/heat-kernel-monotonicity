/-
A compact metric matrix orbit with precisely coroot periods is simply connected.
-/
import PolarHeat.SameRayClass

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

variable (q : M.Orbit X) {U V : H →L[ℝ] H} {a : X} {F : Submodule ℝ T} (h : M.Flat F)

open Set Function
open scoped unitInterval
variable [CompactSpace X] {v w z : T}

variable [FiniteDimensional ℝ T]

variable (hp : M.periods h ≤ corootSpan (M.roots h))
include q hp

theorem contract_pole (p : Path q.o q.o) : p.Homotopic (Path.refl q.o) := by
  obtain ⟨d⟩ := q.normal
  obtain ⟨m⟩ := d.interpolation
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_closedBall q.o).mp isCompact_univ.isBounded
  let B := Metric.closedBall (0:T) r
  haveI : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall ..)
  let e := fun z : B => q.exp z
  have hs : Surjective e := by
    intro y
    obtain ⟨v,hv,hn⟩ := q.shortest y
    exact ⟨⟨v,by
      unfold B
      rw [Metric.mem_closedBall,dist_zero_right,hn,dist_comm]
      exact hr (mem_univ y)⟩,hv⟩
  have hz : (0:T) ∈ B := Metric.mem_closedBall_self
    (le_trans dist_nonneg (show dist q.o q.o ≤ r from hr (mem_univ _)))
  exact m.contract (q.exp_cont.comp continuous_subtype_val) hs (fun z => q.radialPath z)
    (q.exp_cont.comp (continuous_snd.subtype_val.smul continuous_fst.subtype_val))
    (fun v w e => (q.same_class h hp e).paths e)
    ⟨0,hz⟩ q.zero (fun t => by change q.exp ((t:ℝ) • (0:T)) = _; rw [smul_zero,q.zero]) p

theorem simply_connected : SimplyConnectedSpace X := by
  rw [simply_connected_iff_loops_nullhomotopic]
  constructor
  · refine ⟨⟨q.o⟩,fun x y => ?_⟩
    obtain ⟨v,rfl,-⟩ := q.shortest x
    obtain ⟨w,rfl,-⟩ := q.shortest y
    exact ⟨(q.radialPath v).symm.trans (q.radialPath w)⟩
  intro x p
  obtain ⟨U,hu,hx⟩ := q.transitive x
  let f := q.move U
  have he : q.o = f.symm x := by rw [← hx];exact (f.symm_apply_apply _).symm
  have ht := q.contract_pole h hp ((p.map f.symm.continuous).cast he he)
  have hq := (ht.map ⟨f,f.continuous⟩).pathCast hx.symm hx.symm
  convert hq using 1
  · ext t
    exact (f.apply_symm_apply (p t)).symm
  ext t
  exact hx.symm

end Orbit
end SymmetricPair
end
end PolarHeat
