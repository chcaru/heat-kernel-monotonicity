/-
A comparison factor that spreads the strict bounds from a neighborhood of the pole.
-/
import ClassicalGroups.Growth

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Triangle
noncomputable section

open Turns Wronskians Weyl SmallRanks

variable {t x y a b : ℝ} {F G U V E : Scalar}

structure Front where
  c : ℝ
  B : ℝ
  r : ℝ
  L : ℝ
  hc : 0 < c
  hb : 0 < B
  hr : 0 < r
  hl : 20*B ≤ L
  hq : 3*L ≤ B^2*r

namespace Front
variable (D : Front)

def main : Scalar := fun t x y => exp (-D.B * radius x y - D.L*t)

def back (t : ℝ) := exp (-D.B * D.r - 2*D.L*t)

def phi : Scalar := fun t x y => D.c * (D.main t x y - D.back t)

theorem lp : 0 < D.L := by linarith [D.hl,D.hb]

theorem small (ht : 0 ≤ t) (hr : radius x y ≤ D.r/2) :
    4 * D.back t ≤ D.main t x y := by
  have h1 : 3 ≤ D.B * D.r / 2 := by
    apply le_of_mul_le_mul_left _ D.hb
    nlinarith [D.hq,D.hl,D.hb]
  have h2 : 4 ≤ exp (D.B * (D.r-radius x y) + D.L*t) := by
    nlinarith [add_one_le_exp (D.B * (D.r-radius x y) + D.L*t),D.hb,D.lp]
  apply (mul_le_mul_of_nonneg_right h2 (exp_pos _).le).trans
  unfold main
  rw [← exp_add]
  exact le_of_eq (congrArg exp (by ring))

theorem speed (ht : 0 ≤ t) (hp : 0 < D.phi t x y) :
    -D.L * D.main t x y + 2*D.L * D.back t ≤
      (2*D.B^2 * radius x y - 10*D.B) * D.main t x y := by
  have h := D.hl
  have hb := D.hb
  have hl := D.lp
  have hm : 0 < D.main t x y := exp_pos _
  have h0 : D.back t < D.main t x y :=
    sub_pos.mp (pos_of_mul_pos_right hp D.hc.le)
  rcases le_total (radius x y) (D.r/2) with h1|h1
  · have h2 := D.small ht h1
    have h3 : -D.L/2 ≤ 2*D.B^2 * radius x y - 10*D.B := by
      linarith [mul_nonneg (sq_nonneg D.B) (radius_nn x y)]
    linear_combination D.L/2 * h2 + D.main t x y * h3
  · have h3 : D.L ≤ 2*D.B^2 * radius x y - 10*D.B := by
      linarith [D.hq,mul_le_mul_of_nonneg_left h1 (sq_nonneg D.B)]
    linear_combination 2*D.L * h0.le + D.main t x y * h3

theorem base (x y : ℝ) (h : 0 < D.phi 0 x y) :
    radius x y < D.r ∧ D.phi 0 x y ≤ D.c := by
  have h1 := sub_pos.mp (pos_of_mul_pos_right h D.hc.le)
  simp only [main,back,mul_zero,sub_zero,exp_lt_exp] at h1
  have hb := D.hb
  refine ⟨lt_of_mul_lt_mul_left ?_ hb.le,?_⟩
  · linarith
  · have hm : D.main 0 x y ≤ 1 := by
      rw [main,mul_zero,sub_zero,exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (radius_nn x y)
    exact mul_le_of_le_one_right D.hc.le ((sub_le_self _ (exp_pos _).le).trans hm)


def floor (t : ℝ) := D.c * (exp (-D.B * (4*π^2) - D.L*t) - D.back t)

theorem floor_pos (h : D.B * (4*π^2) < D.L*t) : 0 < D.floor t :=
  mul_pos D.hc (sub_pos.mpr (exp_lt_exp.mpr (by nlinarith [D.hb,D.hr])))

theorem lower (t : ℝ) (hc : cell true x y) : D.floor t ≤ D.phi t x y := by
  have h1 : radius x y ≤ 4*π^2 := by
    unfold radius
    nlinarith [hc.1,cell_x hc,cell_y hc,hc.2.2.1,pi_pos]
  unfold floor phi main
  apply mul_le_mul_of_nonneg_left _ D.hc.le
  apply sub_le_sub <;> first | exact le_rfl | rw [exp_le_exp]; nlinarith [D.hb]

theorem find (ha : 0 < a) {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    ∃ D : Front, D.c = c ∧ D.r = r ∧ 0 < D.floor a := by
  let C := 20 + 4*π^2/a
  have hl : 20 ≤ C := by unfold C; exact le_add_of_nonneg_right (by positivity)
  have hp : 4*π^2 < C*a := by
    unfold C
    rw [add_mul,div_mul_cancel₀ _ ha.ne']
    linarith
  have hC : 0 < C := by linarith
  let B := 3*C/r
  have hb : 0 < B := by unfold B; positivity
  let D : Front := ⟨c,B,r,C*B,hc,hb,hr,mul_le_mul_of_nonneg_right hl hb.le,by
    have he : B*r = 3*C := div_mul_cancel₀ _ hr.ne'
    linear_combination -B*he⟩
  refine ⟨D,rfl,rfl,D.floor_pos ?_⟩
  change B * (4*π^2) < C*B*a
  linear_combination B*hp

end Front
end
end HeatKernel.FirstFoot.Triangle
