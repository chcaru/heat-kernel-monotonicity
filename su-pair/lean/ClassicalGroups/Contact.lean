/-
Free comparison with both traced constants frozen at the point of contact.
-/
import ClassicalGroups.Augment

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Triangle
noncomputable section

open Turns Wronskians Weyl SmallRanks

variable {t x y a b : ℝ} {F G U V E : Scalar}

def frozen (a p q : ℝ) : Scalar :=
  start a (remove (remove reduced weighted p) three q)

theorem frozen_free (ha : 0 < a) (p q : ℝ) : Free (frozen a p q) :=
  ((heat_free.sub weighted_free p).sub (.flat flat_three) q).later ha

theorem frozen_at (a p q u x y : ℝ) :
    frozen a p q u x y =
      (heat (later a u) x y - p*reference (later a u) x y - q) * three (later a u) x y := by
  unfold frozen start remove reduced weighted later
  ring

variable {D : Front} {i : Bool} {p q : ℝ}

theorem frozen_grad (ha : 0 < a) (p q : ℝ) (i : Bool) (u x y : ℝ) :
    dir i (frozen a p q) u x y =
      (dir i heat (later a u) x y + p*(exp (-(8/3)*later a u) * slope i x y)) *
        three (later a u) x y +
      (heat (later a u) x y - p*reference (later a u) x y - q) * dir i three (later a u) x y := by
  have he : frozen a p q u = fun x y =>
      (heat (later a u) x y - p*reference (later a u) x y - q) * three (later a u) x y :=
    funext fun x => funext fun y => frozen_at _ _ _ _ _ _
  have h := later_pos ha u
  have hh := Caloric.flat flat_three
  cases i
  · change dy _ _ _ _ = _
    rw [dy,he]
    exact ((((hdy h x y).fun_sub ((reference_y _ _ _).const_mul p)).sub_const q).fun_mul
      (hh.dy_at h x y)).congr_deriv (by simp only [dir,slope,Bool.false_eq_true,if_false]; ring)
      |>.deriv
  · change dx _ _ _ _ = _
    rw [dx,he]
    exact ((((hdx h x y).fun_sub ((reference_x _ _ _).const_mul p)).sub_const q).fun_mul
      (hh.dx_at h x y)).congr_deriv (by simp only [dir,slope,if_true]; ring) |>.deriv

theorem contact (ha : 0 < a) (D : Front) (i : Bool) (p q : ℝ)
    {A : ℝ → ℝ → ℝ} (h : ∀ t x y, inside x y → dir i three t x y = A x y * three t x y)
    (u : ℝ) (hi : inside x y) :
    augmented D a i u x y =
      plus (dir i (frozen a p q)) (correction D.phi (start a (model i)) p) u x y -
      A x y * frozen a p q u x y := by
  rw [plus,frozen_grad ha,h _ _ _ hi,frozen_at]
  unfold augmented correction start model later
  ring

theorem agrees (ha : 0 < a) (D : Front) (i : Bool)
    (hq : q = heat (later a t) x y - D.phi t x y * reference (later a t) x y) :
    dir i (frozen a (D.phi t x y) q) t x y = augmented D a i t x y := by
  rw [frozen_grad ha,hq,sub_self,zero_mul,add_zero]
  unfold augmented start model later
  ring

theorem row (ha : 0 < a) (ht : 0 < t) (hi : inside x y) (hy : 0 ≤ y)
    (hp : 0 < augmented D a i t x y) (hm : Maximum (augmented D a i) t x y)
    {A : ℝ → ℝ → ℝ} (h : ∀ t x y, inside x y → dir i three t x y = A x y * three t x y)
    {c d : ℝ} (hs : Slope A x y c d) :
    0 ≤ c*augmented D a true t x y + d/3*augmented D a false t x y := by
  let q := heat (later a t) x y - D.phi t x y * reference (later a t) x y
  have hf := frozen_free ha (D.phi t x y) q
  have hd : Caloric (dir i (frozen a (D.phi t x y) q)) := by
    cases i; exact hf.second; exact hf.first
  rw [← agrees ha D true (q := q) rfl,← agrees ha D false (q := q) rfl]
  refine localized ht hm hs hf.value ((model_sub ha ht hi hy hp).add hd ht) ?_ ?_
  · rw [frozen_at,show _ - _ = q from rfl,sub_self,zero_mul]
  · filter_upwards [hi.open_section] with u hu
    filter_upwards [hu] with v hv
    exact fun s => contact ha D i _ _ h s hv

theorem no_first (ha : 0 < a) (ht : 0 < t) (hi : inside x y) (hy : 0 ≤ y)
    (hp : 0 < augmented D a true t x y)
    (hh : augmented D a false t x y ≤ augmented D a true t x y)
    (hm : Maximum (augmented D a true) t x y) : False := by
  obtain ⟨A,H,h⟩ := gauge_three.first
  obtain ⟨c,d,hs,hd,hc⟩ := h x y hi hy
  have h1 := row ha ht hi hy hp hm H hs
  linarith [mul_neg_of_neg_of_pos hc hp, mul_le_mul_of_nonneg_left hh hd]

theorem no_second (ha : 0 < a) (ht : 0 < t) (hi : inside x y) (hy : 0 ≤ y)
    (hp : 0 < augmented D a false t x y)
    (hh : augmented D a true t x y ≤ augmented D a false t x y)
    (hm : Maximum (augmented D a false) t x y) : False := by
  obtain ⟨A,H,h⟩ := gauge_three.second rfl
  obtain ⟨c,d,hs,hd,hc⟩ := h x y hi hy
  have h1 := row ha ht hi hy hp hm H hs
  linarith [mul_neg_of_neg_of_pos hc hp, mul_le_mul_of_nonneg_left hh hd]
end
end HeatKernel.FirstFoot.Triangle
