/-
Smoothness of the spatial variables of the compactified family,
including the limiting time. Only continuity is used in time.
-/
import AnalyticMix.Patch
import CommonRay.UniformValue

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.AnalyticMix
noncomputable section

open Turns Weyl MatrixHeat

open Metric MetricHeat

variable {n d : ℕ} {X : Fin d → Mat n} {g : SU n} {r t : ℝ}

open CommonRay Lattice

theorem sector_smooth (hn : 0 < n) (h : ℤ) (q : Time) (p : Space n) (hp : 0 < p.1.re) :
    ContDiffAt ℂ ∞ (CommonRay.sector hn h q) p := by
  obtain ⟨r,hr,w,hw,hb⟩ := neighborhood hn p hp h
  refine contDiffAt_infty.mpr (normal_sum
    (f := fun m : Fiber n h => fun y => (shade m.val q:ℂ) * term hn m.val y)
    (fun m => contDiff_const.mul (term_smooth hn m.val)) hr hw ?_)
  intro m y hy
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (shade_small _ _)).trans (hb m y hy)

def anchor (hn : 0 < n) (q : Time) (M : Mat n) :=
  family hn q (((1:ℝ):ℂ),M)

theorem anchor_smooth (hn : 0 < n) (q : Time) : ContDiff ℂ ∞ (anchor hn q) := by
  rw [contDiff_iff_contDiffAt]
  intro M
  have hc : ContDiffAt ℂ ∞ (family hn q) (((1:ℝ):ℂ),M) :=
    ContDiffAt.sum (fun i _ => sector_smooth hn (i:Fin n).val q _ zero_lt_one)
  exact hc.comp M (contDiffAt_const.prodMk contDiffAt_id)

theorem anchor_joint (hn : 0 < n) : Continuous (Function.uncurry (anchor hn)) := by
  have hc : Continuous (fun z : Time × Mat n => (z.1,((1:ℝ):ℂ),z.2)) :=
    continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
  refine continuous_iff_continuousAt.mpr fun z => ?_
  have hd : ContinuousAt (fun w : Time × Space n => family hn w.1 w.2)
      (z.1,((1:ℝ):ℂ),z.2) :=
    tendsto_finsetSum _ (fun i _ => sector_cont hn (i:Fin n).val z.1 _ zero_lt_one)
  exact ContinuousAt.comp (f := fun z : Time × Mat n => (z.1,((1:ℝ):ℂ),z.2))
    hd hc.continuousAt

def anchored (hn : 0 < n) (X : Fin d → Mat n) (g : SU n) (q : Time) (z : Plane d) :=
  anchor hn q (patch X g z) - anchor hn q 1

theorem anchored_joint (hn : 0 < n) (X : Fin d → Mat n) (g : SU n) :
    Continuous (Function.uncurry (anchored hn X g)) :=
  ((anchor_joint hn).comp (continuous_fst.prodMk
    ((patch_smooth X g).continuous.comp continuous_snd))).sub
    ((anchor_joint hn).comp (continuous_fst.prodMk continuous_const))

theorem anchored_bound (hn : 0 < n) (X : Fin d → Mat n) (g : SU n) :
    ∃ C, ∀ q, ∀ z ∈ closedBall (0:Plane d) 1, ‖anchored hn X g q z‖ ≤ C := by
  have hc : IsCompact ((Set.univ : Set Time) ×ˢ closedBall (0:Plane d) 1) :=
    isCompact_univ.prod (isCompact_closedBall _ _)
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn (anchored_joint hn X g).continuousOn
  exact ⟨C,fun q z hz => hC (q,z) ⟨Set.mem_univ _,hz⟩⟩

end
end HeatKernel.FirstFoot.AnalyticMix
