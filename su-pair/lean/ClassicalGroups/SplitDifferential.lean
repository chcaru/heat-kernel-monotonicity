/-
Split off the kernel of a constant-rank differential at a single point and invert the normal factor.
-/
import ClassicalGroups.SegmentAverage

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.ClassicalGroups.Matching
noncomputable section

open Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]


omit [FiniteDimensional ℝ V] in
theorem split_map (T : V →L[ℝ] E) :
    ∃ J : E →L[ℝ] V, ∀ y, T (J (T y)) = T y := by
  obtain ⟨g,hg⟩ := T.toLinearMap.rangeRestrict.exists_rightInverse_of_surjective
    T.toLinearMap.range_rangeRestrict
  obtain ⟨j,hj⟩ := g.exists_extend
  refine ⟨j.toContinuousLinearMap,fun y => ?_⟩
  have a := DFunLike.congr_fun hj (T.toLinearMap.rangeRestrict y)
  have b := DFunLike.congr_fun hg (T.toLinearMap.rangeRestrict y)
  exact (congrArg T a).trans (congrArg Subtype.val b)

omit [FiniteDimensional ℝ E] in
theorem smooth_inverse_near {A : E → V →L[ℝ] V} {x : E}
    (ha : ContDiff ℝ ∞ A) (he : A x = 1) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (fun z => Ring.inverse (A z)) y ∧
      (∀ v, Ring.inverse (A y) (A y v) = v) := by
  letI := FiniteDimensional.complete ℝ V
  have hu : IsUnit (A x) := he.symm ▸ isUnit_one
  filter_upwards [ha.continuous.continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds hu)] with y hy
  change IsUnit (A y) at hy
  refine ⟨?_,fun v => DFunLike.congr_fun (Ring.inverse_mul_cancel _ hy) v⟩
  have hi : ContDiffAt ℝ ∞ Ring.inverse (A y) := by
    obtain ⟨a,ea⟩ := hy
    rw [← ea]
    exact contDiffAt_ringInverse ℝ a
  exact hi.comp y ha.contDiffAt


theorem recover_normal {q : V → E} (hq : ContDiff ℝ ∞ q)
    (hk : ∀ᶠ x in 𝓝 (0:V), fderiv ℝ q 0 x = 0 → q x = 0) :
    ∃ (R : V →L[ℝ] V) (A : V → E →L[ℝ] V), ∀ᶠ x in 𝓝 (0:V),
      ContDiffAt ℝ ∞ A x ∧ q (R x) = 0 ∧ A x (q x) = x - R x := by
  let T := fderiv ℝ q 0
  obtain ⟨J,hj⟩ := split_map T
  let R := ContinuousLinearMap.id ℝ V - J.comp T
  let C := fun x => chord q (R x) (x - R x)
  have hc : ContDiff ℝ ∞ C := chord_smooth (g := fun _ => q) (hq.comp contDiff_snd)
    R.contDiff (contDiff_id.sub R.contDiff)
  let B := fun x => 1 + J.comp (C x - T)
  have hb : ContDiff ℝ ∞ B := contDiff_const.add (contDiff_const.clm_comp (hc.sub contDiff_const))
  have he : B 0 = 1 := by simp [B,C,T,chord_zero]
  have ht := R.continuous.tendsto 0
  rw [map_zero] at ht
  refine ⟨R,fun x => (Ring.inverse (B x)).comp J,?_⟩
  filter_upwards [smooth_inverse_near hb he,ht.eventually hk] with x hx hu
  have hr : q (R x) = 0 := hu (by change T (x - J (T x)) = 0; rw [map_sub,hj,sub_self])
  have eq : C x (x - R x) = q x := by
    unfold C
    rw [chord_eval hq,add_sub_cancel,hr,sub_zero]
  refine ⟨hx.1.clm_comp contDiffAt_const,hr,?_⟩
  have hbr : B x (x - R x) = J (q x) := by
    change x - R x + J (C x (x-R x) - T (x-R x)) = J (q x)
    rw [eq]
    have hh : x - R x = J (T x) := sub_sub_cancel x _
    rw [hh,hj,map_sub]
    abel
  simpa only [← hbr,ContinuousLinearMap.comp_apply] using hx.2 (x - R x)
end
end HeatKernel.ClassicalGroups.Matching
