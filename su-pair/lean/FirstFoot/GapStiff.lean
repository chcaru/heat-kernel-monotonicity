/-
A summable stiffness estimate relative to a fixed earlier row.
-/
import FirstFoot.GapStrict
import FirstFoot.StrictCenters

open Finset Real

namespace HeatKernel.FirstFoot
noncomputable section

namespace GapOrder

def cap (d : ℝ) (i k : ℤ) := responseCoeff d * Circle.k 1 (((k:ℝ)-i)*d)

variable {d : ℝ} {i j k : ℤ} {X : ℤ → ℝ}

theorem cap_pos (d : ℝ) (i k : ℤ) : 0 < cap d i k :=
  mul_pos (responseCoeff_pos d) (Circle.at_one.pos _)

theorem cap_eq (d : ℝ) (i j : ℤ) : cap d i j = cap d j i := by
  unfold cap
  rw [← neg_sub (i:ℝ), neg_mul, Circle.k,Circle.k,cosh_neg]

theorem cap_sum (hd : 0 < d) (i : ℤ) :
    HasSum (cap d i) (responseCoeff d*controlSum d i) :=
  (controlSum_series hd i).mul_left _

theorem cap_bound (hd : 0 < d) (hs : Separated X d) (hij : i < j) :
    stiffness (X j-X i) ≤ cap d i j := by
  have hh : d ≤ ((j:ℝ)-i)*d := le_mul_of_one_le_left hd.le (by
    exact_mod_cast (show (1:ℤ) ≤ j-i by omega))
  have hl := hs i j hij.le
  exact (stiffness_anti (hd.trans_le hh) ((hd.trans_le hh).trans_le hl) hl).trans
    (stiffness_dominance hd hh)

def drop (x w : ℝ) := force x-force (x+w)

theorem drop_nonneg {x w : ℝ} (hx : 0 < x) (hw : 0 ≤ w) :
    0 ≤ drop x w :=
  sub_nonneg.mpr (force_anti hx (add_pos_of_pos_of_nonneg hx hw)
    (le_add_of_nonneg_right hw))

theorem drop_cap (hd : 0 < d) (hs : Separated X d) (hx : StrictMono X)
    (hij : i < j) {a b r : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hr : b-a ≤ r) :
    drop (X j-X i) b - drop (X j-X i) a ≤ cap d i j * r := by
  have hh := force_upper (sub_pos.mpr (hx hij)) (le_add_of_nonneg_right ha)
    (add_le_add le_rfl hab)
  have hu := mul_le_mul (cap_bound hd hs hij) hr (sub_nonneg.mpr hab) (cap_pos d i j).le
  unfold drop
  linarith only [hh,hu]

end GapOrder

end
end HeatKernel.FirstFoot
