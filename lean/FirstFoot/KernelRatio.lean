/-
The comparison on the line that completes the kernel estimate in Section 8.
All the arguments are on the nonnegative half-line.
-/
import FirstFoot.Hyperbolic

open Real Set
namespace HeatKernel.FirstFoot
noncomputable section

def lineKernel (y : ℝ) : ℝ := 1 / (1 + cosh y)

theorem sinh_tangent {x : ℝ} (hx : 0 ≤ x) : sinh x ≤ x * cosh x := by
  let F := fun t : ℝ => t * cosh t - sinh t
  have hd (t : ℝ) : HasDerivAt F (t * sinh t) t := by
    have h := ((hasDerivAt_id' t).fun_mul (hasDerivAt_cosh t)).fun_sub (hasDerivAt_sinh t)
    exact h.congr_deriv (by ring)
  have hF : MonotoneOn F (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => t * sinh t)
      (convex_Ici _) (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).hasDerivWithinAt) ?_
    intro t ht
    rw [interior_Ici, mem_Ioi] at ht
    positivity
  have h := hF (self_mem_Ici) hx hx
  simpa [F, sub_nonneg] using h

private theorem tanh_diff {x d : ℝ} (hx : 0 < x) (hd : 0 ≤ d) :
    tanh (x+d) - tanh x ≤ d / cosh x ^ 2 := by
  have hc := cosh_pos x
  have hp := cosh_pos (x+d)
  have hs := sinh_pos_iff.mpr hx
  have hu : 0 ≤ sinh d := sinh_nonneg_iff.mpr hd
  have h1 : cosh x * cosh d ≤ cosh (x+d) := by
    rw [cosh_add]
    exact le_add_of_nonneg_right (mul_nonneg hs.le hu)
  have h2 : sinh d * cosh x ≤ d * cosh (x+d) := by
    have h3 := mul_le_mul_of_nonneg_right (sinh_tangent hd) hc.le
    linarith only [h3, mul_le_mul_of_nonneg_left h1 hd]
  have he := Real.sinh_sub (x+d) x
  rw [show x+d-x = d by ring] at he
  rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh]
  field_simp
  linarith only [h2, congrArg (fun v => v * cosh x) he]

private theorem tanh_square_bound {L S : ℝ} (h : GapBounds S L) :
    (tanh (L/2) / tanh (S/2))^2 - 1 ≤ (17/8) * (L-S) / sinh S := by
  have hs := h.pos
  have hl := hs.trans_le h.le
  have hd : 0 ≤ L-S := by linarith [h.le]
  have ht : 0 < tanh (S/2) := by rw [tanh_eq_sinh_div_cosh]; positivity
  have hc := cosh_pos (S/2)
  have hu : 0 < sinh S := sinh_pos_iff.mpr hs
  have h1 := tanh_diff (show 0 < S/2 by positivity) (show 0 ≤ (L-S)/2 by positivity)
  rw [show S/2+(L-S)/2 = L/2 by ring] at h1
  let r := tanh (L/2) / tanh (S/2)
  have h2 : r - 1 ≤ (L-S)/sinh S := by
    calc
      r - 1 = (tanh (L/2)-tanh (S/2)) / tanh (S/2) := by
        dsimp [r]
        field_simp
      _ ≤ ((L-S)/2 / cosh (S/2)^2) / tanh (S/2) := div_le_div_of_nonneg_right h1 ht.le
      _ = (L-S)/sinh S := by
        rw [tanh_eq_sinh_div_cosh, sinh_double S]
        field_simp
  have h3 : r + 1 ≤ 17/8 := by
    have h4 := div_le_div_of_nonneg_left hd hs (self_le_sinh_iff.mpr hs.le)
    have h5 : (L-S)/S ≤ 1/8 := (div_le_iff₀ hs).mpr (by linarith [h.relative])
    linarith
  have hp : 0 ≤ r := by
    dsimp [r]
    rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh]
    positivity
  change r^2 - 1 ≤ _
  rw [show r^2-1 = (r+1)*(r-1) by ring, mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ r+1)).trans
    (mul_le_mul_of_nonneg_right h3 (by positivity))

private theorem cosh_diff (x y : ℝ) :
    cosh y - cosh x = 2*sinh ((y+x)/2) * sinh ((y-x)/2) := by
  have h1 := Real.cosh_add ((y+x)/2) ((y-x)/2)
  have h2 := Real.cosh_sub ((y+x)/2) ((y-x)/2)
  rw [show (y+x)/2+(y-x)/2 = y by ring] at h1
  rw [show (y+x)/2-(y-x)/2 = x by ring] at h2
  linarith only [h1,h2]

private theorem one_add_cosh (x : ℝ) : 1+cosh x = 2*cosh (x/2)^2 := by
  have h := Real.cosh_two_mul (x/2)
  rw [show 2*(x/2) = x by ring] at h
  linarith only [h, Real.cosh_sq (x/2)]

private theorem line_diff (x y : ℝ) :
    lineKernel x - lineKernel y =
      (sinh ((y+x)/2) * sinh ((y-x)/2)) / (2 * cosh (x/2)^2 * cosh (y/2)^2) := by
  unfold lineKernel
  have hx := cosh_pos x
  have hy := cosh_pos y
  rw [div_sub_div _ _ (by positivity : 1+cosh x ≠ 0) (by positivity : 1+cosh y ≠ 0)]
  rw [one_mul, mul_one, add_sub_add_left_eq_sub, cosh_diff, one_add_cosh, one_add_cosh]
  ring

private theorem line_ratio_formula {L S a : ℝ} (hs : 0 < S) (ha : 0 ≤ a) :
    (lineKernel (S+a)-lineKernel (L-a)) / (lineKernel a-lineKernel (S+a)) =
      sinh ((L+S)/2) / sinh (S/2) *
      (sinh ((L-S)/2-a) / cosh ((L-a)/2)^2) *
      (cosh (a/2)^2 / sinh (S/2+a)) := by
  rw [line_diff, line_diff, show (L-a+(S+a))/2 = (L+S)/2 by ring,
    show (L-a-(S+a))/2 = (L-S)/2-a by ring, show (S+a+a)/2 = S/2+a by ring,
    show (S+a-a)/2 = S/2 by ring]
  field_simp

private theorem exp_sinh_shift (x d : ℝ) (hd : 0 ≤ d) :
    exp d * sinh x ≤ sinh (x+d) := by
  rw [← cosh_add_sinh, sinh_add]
  linarith only [mul_le_mul_of_nonneg_right (sinh_lt_cosh x).le (sinh_nonneg_iff.mpr hd)]

private theorem cosh_shift (x d : ℝ) (hd : 0 ≤ d) :
    cosh (x+d) ≤ exp d * cosh x := by
  rw [← cosh_add_sinh, cosh_add]
  linarith only [mul_le_mul_of_nonneg_right (sinh_lt_cosh x).le (sinh_nonneg_iff.mpr hd)]

private theorem shift_div_cosh {u v a : ℝ} (ha : 0 ≤ a) (hu : a ≤ u) :
    sinh (u-a) / cosh (v-a/2)^2 ≤ sinh u / cosh v^2 := by
  have h1 := cosh_shift (v-a/2) (a/2) (by positivity)
  rw [sub_add_cancel] at h1
  have h2 := pow_le_pow_left₀ (cosh_pos _).le h1 2
  rw [mul_pow, sq (exp _), ← exp_add, add_halves] at h2
  have h3 := exp_sinh_shift (u-a) a ha
  rw [sub_add_cancel] at h3
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ sinh (u-a) * (exp a * cosh (v-a/2)^2) :=
      mul_le_mul_of_nonneg_left h2 (sinh_nonneg_iff.mpr (sub_nonneg.mpr hu))
    _ = exp a * sinh (u-a) * cosh (v-a/2)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)

private theorem shift_div_sinh {s a : ℝ} (hs : 0 < s) (ha : 0 ≤ a) :
    cosh (a/2)^2 / sinh (s+a) ≤ 1 / sinh s := by
  have h1 := cosh_shift 0 (a/2) (by positivity)
  rw [zero_add, cosh_zero, mul_one] at h1
  have h2 := pow_le_pow_left₀ (cosh_pos _).le h1 2
  rw [sq (exp _), ← exp_add, add_halves] at h2
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans (exp_sinh_shift s a ha)

private theorem line_at_zero {L S : ℝ} (hs : 0 < S) :
    (lineKernel S-lineKernel L) / (lineKernel 0-lineKernel S) =
      (tanh (L/2) / tanh (S/2))^2 - 1 := by
  have hp (x : ℝ) : lineKernel 0 - lineKernel x = tanh (x/2)^2 / 2 := by
    unfold lineKernel
    rw [cosh_zero, one_add_cosh, tanh_eq_sinh_div_cosh]
    field_simp
    linarith only [cosh_sq (x/2)]
  rw [show lineKernel S-lineKernel L =
      (lineKernel 0-lineKernel L)-(lineKernel 0-lineKernel S) by ring, hp, hp]
  have ht : 0 < tanh (S/2) := by rw [tanh_eq_sinh_div_cosh]; positivity
  field_simp

/-- The nonperiodic comparison, valid on the entire exceptional arc segment. -/
theorem GapBounds.line_ratio {L S a : ℝ} (h : GapBounds S L)
    (ha : 0 ≤ a) (hw : a ≤ (L-S)/2) :
    (lineKernel (S+a)-lineKernel (L-a)) / (lineKernel a-lineKernel (S+a)) ≤
      (17/8) * (L-S) / sinh S := by
  have hs := h.pos
  have hl := hs.trans_le h.le
  refine le_trans ?_ (tanh_square_bound h)
  rw [← line_at_zero hs]
  have h0 := line_ratio_formula (L := L) hs (le_refl (0:ℝ))
  simp only [add_zero, sub_zero, zero_div, cosh_zero, one_pow] at h0
  rw [h0, line_ratio_formula hs ha, show (L-a)/2 = L/2-a/2 by ring]
  have hd : 0 ≤ (L-S)/2 := ha.trans hw
  have hsub : 0 ≤ (L-S)/2-a := sub_nonneg.mpr hw
  exact mul_le_mul (mul_le_mul_of_nonneg_left (shift_div_cosh ha hw) (by positivity))
    (shift_div_sinh (by positivity) ha) (by positivity) (by positivity)

end
end HeatKernel.FirstFoot
