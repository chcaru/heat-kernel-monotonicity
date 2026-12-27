/-
The force integral to infinity along an affine ray.
-/
import FirstFoot.GapPressure

open Finset Real Filter Set
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Pressure

def ray (T a r t : ℝ) := a+(t-T)*r

def future (T a r t : ℝ) := 4*pressure (ray T a r t)/r

variable {T a r t : ℝ}

theorem ray_pos (ha : 0 < a) (hr : 0 < r) (ht : T ≤ t) : 0 < ray T a r t :=
  add_pos_of_pos_of_nonneg ha (mul_nonneg (sub_nonneg.mpr ht) hr.le)

theorem future_pos (ha : 0 < a) (hr : 0 < r) (ht : T ≤ t) : 0 < future T a r t :=
  div_pos (mul_pos (by norm_num) (pos (ray_pos ha hr ht))) hr

theorem future_zero (T a : ℝ) (hr : 0 < r) :
    Tendsto (future T a r) atTop (𝓝 0) := by
  have h : Tendsto (ray T a r) atTop atTop := by
    unfold ray
    simp_rw [sub_eq_add_neg]
    exact tendsto_atTop_add_const_left _ a
      ((tendsto_atTop_add_const_right _ (-T) tendsto_id).atTop_mul_const hr)
  have hp := ((atTop_zero.comp h).const_mul 4).div_const r
  rw [mul_zero,zero_div] at hp
  exact hp

theorem future_deriv (ha : 0 < a) (hr : 0 < r) (ht : T ≤ t) :
    HasDerivAt (future T a r) (-force (ray T a r t)) t := by
  have h : HasDerivAt (ray T a r) r t := by
    unfold ray
    simpa only [one_mul] using ((((hasDerivAt_id' t).sub_const T).mul_const r).const_add a)
  have hp := (((deriv (ray_pos ha hr ht)).comp t h).const_mul 4).div_const r
  apply hp.congr_deriv
  field_simp

theorem remaining {V F : ℝ → ℝ} {b s M : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hb : 0 < b) (hs : 0 < s)
    (hV : ∀ t, T ≤ t → HasDerivAt V (F t) t)
    (hM : ∀ t, T ≤ t → V t ≤ M)
    (hF : ∀ t, T ≤ t → force (ray T a r t)-force (ray T b s t) ≤ F t) :
    4*pressure a/r - 4*pressure b/s ≤ M - V T := by
  let H := fun t => V t + future T a r t - future T b s t
  let D := fun t => F t - force (ray T a r t) + force (ray T b s t)
  have hd (t) (ht : T ≤ t) : HasDerivAt H (D t) t := by
    have h := ((hV t ht).fun_add (future_deriv ha hr ht)).fun_sub (future_deriv hb hs ht)
    apply h.congr_deriv
    dsimp [D]
    ring
  have hm : MonotoneOn H (Ici T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := D) (convex_Ici _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt) ?_
    intro t ht
    dsimp [D]
    linarith only [hF t (interior_subset ht)]
  have hu : H T ≤ M+0 := by
    refine ge_of_tendsto ((future_zero T a hr).const_add M) ?_
    filter_upwards [eventually_ge_atTop T] with t ht
    exact (hm self_mem_Ici ht ht).trans ((sub_le_self _
      (future_pos hb hs ht).le).trans (add_le_add (hM t ht) le_rfl))
  simp only [H, future, ray, sub_self,zero_mul,add_zero] at hu
  linarith only [hu]

end Pressure

end
end HeatKernel.FirstFoot
