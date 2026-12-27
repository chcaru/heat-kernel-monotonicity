/-
The scalar force in (11) and the two comparison inequalities in Lemma 7.1.
-/
import FirstFoot.Barrier
import FirstFoot.KernelRatio

open Real Set
namespace HeatKernel.FirstFoot
noncomputable section

def force (x : ℝ) : ℝ := cosh (x/2) / sinh (x/2)^3

theorem force_pos {x : ℝ} (hx : 0 < x) : 0 < force x := by
  unfold force
  positivity

theorem force_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt force (-stiffness x) x := by
  have h := (hasDerivAt_id' x).div_const 2
  have hs : 0 < sinh (x/2) := by positivity
  have d := h.cosh.div (h.sinh.fun_pow 3) (by dsimp; positivity)
  apply d.congr_deriv
  dsimp [stiffness]
  norm_num
  field_simp
  linarith only [cosh_sq (x/2)]

theorem force_cont : ContinuousOn force (Ioi 0) :=
  fun _ hx => (force_deriv hx).continuousAt.continuousWithinAt

theorem stiffness_anti : AntitoneOn stiffness (Ioi 0) := by
  intro x hx y hy hxy
  have h1 : 0 < sinh (x/2) := sinh_pos_iff.mpr (half_pos hx)
  have h2 : 0 < sinh (y/2) := sinh_pos_iff.mpr (half_pos hy)
  have h := sinh_le_sinh.mpr (show x/2 ≤ y/2 by linarith)
  have he {t : ℝ} (ht : 0 < sinh (t/2)) :
      stiffness t = 3 / (2*sinh (t/2)^4) + 1/sinh (t/2)^2 := by
    unfold stiffness
    field_simp
  rw [he h1, he h2]
  gcongr

theorem force_anti : AntitoneOn force (Ioi 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x => -stiffness x)
    (convex_Ioi _) force_cont ?_ ?_
  · intro x hx
    exact (force_deriv (interior_subset hx)).hasDerivWithinAt
  · intro x hx
    exact neg_nonpos.mpr (stiffness_pos (interior_subset hx)).le

theorem force_convex : ConvexOn ℝ (Ioi 0) force := by
  refine MonotoneOn.convexOn_of_deriv (convex_Ioi _) force_cont ?_ ?_
  · intro x hx
    exact (force_deriv (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx y hy h
    rw [(force_deriv (show 0 < x from interior_subset hx)).deriv,
        (force_deriv (show 0 < y from interior_subset hy)).deriv]
    exact neg_le_neg (stiffness_anti (interior_subset hx) (interior_subset hy) h)

theorem force_difference {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    stiffness y * (y-x) ≤ force x-force y := by
  rcases hxy.eq_or_lt with rfl | h
  · simp
  obtain ⟨c, hc, hd⟩ := exists_hasDerivAt_eq_slope force (fun u => -stiffness u) h
    (force_cont.mono (fun _ hz => hx.trans_le hz.1))
    (fun _ hz => force_deriv (hx.trans hz.1))
  have he := (eq_div_iff (sub_pos.mpr h).ne').mp hd
  have hk : stiffness y ≤ stiffness c :=
    stiffness_anti (hx.trans hc.1) (hx.trans h) hc.2.le
  linarith only [he, mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr h.le)]

private theorem force_le_stiffness {x : ℝ} (hx : 0 < x) :
    force x ≤ stiffness x := by
  have hs : 0 < sinh (x/2) := by positivity
  unfold force stiffness
  field_simp
  nlinarith only [cosh_sq (x/2), sq_nonneg (sinh (x/2)-cosh (x/2))]

private theorem hyp_cubic {x : ℝ} (hx : 0 ≤ x) :
    3*sinh x*cosh x ≤ x*(3+2*sinh x^2) := by
  let F := fun y : ℝ => y * (3+2*sinh y^2) - 3*sinh y*cosh y
  have hd (y : ℝ) : HasDerivAt F (4*sinh y*(y*cosh y-sinh y)) y := by
    have h := ((hasDerivAt_id' y).fun_mul
      ((((hasDerivAt_sinh y).fun_pow 2).const_mul 2).const_add 3)).fun_sub
      (((hasDerivAt_sinh y).const_mul 3).fun_mul (hasDerivAt_cosh y))
    apply h.congr_deriv
    norm_num
    linarith only [cosh_sq y]
  have hF : MonotoneOn F (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun y => 4*sinh y*(y*cosh y-sinh y)) (convex_Ici _)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).hasDerivWithinAt) ?_
    intro y hy
    have hy' : 0 ≤ y := interior_subset hy
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (sinh_tangent hy'))
  simpa [F, sub_nonneg] using hF self_mem_Ici hx hx

private theorem force_le_mul_stiffness {x : ℝ} (hx : 0 < x) :
    3*force x ≤ x*stiffness x := by
  have hs : 0 < sinh (x/2) := by positivity
  unfold force stiffness
  field_simp
  linarith only [hyp_cubic (show 0 ≤ x/2 by positivity)]

theorem force_exp_decay {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) :
    exp (y-x) * force y ≤ force x := by
  have he : AntitoneOn (fun z => exp z * force z) (Ioi 0) := by
    have hd (z : ℝ) (hz : 0 < z) :=
      (hasDerivAt_exp z).fun_mul (force_deriv hz)
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun z => exp z * force z + exp z * (-stiffness z)) (convex_Ioi _)
      (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hd z (interior_subset hz)).hasDerivWithinAt) ?_
    intro z hz
    have hp := force_le_stiffness (show 0 < z from interior_subset hz)
    linarith only [mul_le_mul_of_nonneg_left hp (exp_pos z).le]
  rw [exp_sub, div_mul_eq_mul_div, div_le_iff₀ (exp_pos _), mul_comm (force _)]
  exact he hx (hx.trans_le hy) hy

theorem force_cubic_decay {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) :
    y^3 * force y ≤ x^3 * force x := by
  have hd (z : ℝ) (hz : 0 < z) : HasDerivAt (fun t => t^3 * force t)
      (3*z^2*force z + z^3*(-stiffness z)) z := by
    apply ((hasDerivAt_pow 3 z).fun_mul (force_deriv hz)).congr_deriv
    norm_num
  have he : AntitoneOn (fun z => z^3 * force z) (Ioi 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun z => 3*z^2*force z + z^3*(-stiffness z)) (convex_Ioi _)
      (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hd z (interior_subset hz)).hasDerivWithinAt) ?_
    intro z hz
    have hp := force_le_mul_stiffness (show 0 < z from interior_subset hz)
    linarith only [mul_le_mul_of_nonneg_left hp (sq_nonneg z)]
  exact he hx (hx.trans_le hy) hy

theorem force_scale {x y a : ℝ} (hx : 0 < x) (ha : 1 ≤ a) (he : a*x ≤ y) :
    a^3 * force y ≤ force x := by
  have hy : x ≤ y := le_trans (le_mul_of_one_le_left hx.le ha) he
  have h := force_cubic_decay hx hy
  have h' := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg (by linarith : 0 ≤ a) hx.le) he 3) (force_pos (hx.trans_le hy)).le
  apply (mul_le_mul_iff_right₀ (pow_pos hx 3)).mp
  linarith only [h,h']

end
end HeatKernel.FirstFoot
