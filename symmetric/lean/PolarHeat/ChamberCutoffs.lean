/-
An eventual identity at every point, including corners, and compact support for a bounded chamber.
-/
import PolarHeat.ChamberMask

open Filter Metric Finset Real MeasureTheory Module
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Chamber
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y v : V} {t u : ℝ} {w : Mirror V} {W : Finset (Mirror V)}

lemma mask_inside (hx : InteriorPoint (W : Set (Mirror V)) x) :
    ∀ᶠ m : ℕ in atTop, mask W m =ᶠ[𝓝 x] fun _ => (1:ℝ) := by
  have hu (w) (hw : w ∈ W) : ∀ᶠ m : ℕ in atTop, 1 < (m:ℝ) * gap w x :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const
      (show 0 < gap w x from sub_pos.mpr (hx w hw))).eventually (eventually_gt_atTop 1)
  filter_upwards [eventually_all_finset W |>.mpr hu] with m hm
  have hv (w) (hw : w ∈ W) : ∀ᶠ y in 𝓝 x, 1 < (m:ℝ) * gap w y :=
    (show Continuous (fun y => (m:ℝ) * gap w y) by unfold gap;fun_prop).continuousAt.eventually
      (lt_mem_nhds (hm w hw))
  filter_upwards [eventually_all_finset W |>.mpr hv] with y hy using
    prod_eq_one fun w hw => smoothTransition.one_of_one_le (hy w hw).le

lemma mask_eventually (W : Finset (Mirror V)) (x : V) :
    ∀ᶠ m : ℕ in atTop,
      mask W m x = Set.indicator {z | InteriorPoint (W : Set (Mirror V)) z} (fun _ => (1:ℝ)) x ∧
      fderiv ℝ (mask W m) x = 0 := by
  by_cases hx : InteriorPoint (W : Set (Mirror V)) x
  · rw [Set.indicator_of_mem hx]
    filter_upwards [mask_inside hx] with m hm
    exact ⟨hm.self_of_nhds,hm.fderiv_eq.trans (by simp)⟩
  rw [Set.indicator_of_notMem hx]
  exact Eventually.of_forall fun m =>
    ⟨mask_zero (by positivity) hx,mask_out (by positivity) hx⟩

lemma mask_support (hc : IsCompact (region (W : Set (Mirror V)))) (ht : 0 ≤ t) :
    HasCompactSupport (mask W t) := by
  refine HasCompactSupport.of_support_subset_isCompact hc ?_
  intro x hx w hw
  by_contra hn
  exact hx (mask_zero ht (fun h => hn (h w hw).le))

end
end PolarHeat.Chamber
