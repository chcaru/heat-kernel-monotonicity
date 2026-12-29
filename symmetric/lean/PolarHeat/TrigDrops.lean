/-
Comparison of finite drops and symmetric differences on a period, including negative offsets.
-/
import PolarHeat.Cosecant

open Finset Real Filter
open scoped Topology

namespace PolarHeat.PDE
noncomputable section



variable {x y u v a b c d i j k : ℝ}


lemma move_drop (hx : 0 < x) (h : x ≤ y) (hu : 0 ≤ u) (hy : y + u < 1) :
    cosec y - cosec (y+u) ≤ cosec x - cosec (x+u) := by
  have hd (z : ℝ) (hz : z ∈ Set.Icc x y) : HasDerivAt (fun w => cosec w - cosec (w+u))
      (-fall z - -fall (z+u)) z := by
    have h₁ := hx.trans_le hz.1
    have h₂ : z+u < 1 := (add_le_add_left hz.2 u).trans_lt hy
    have ha := (cosec_deriv (add_pos_of_pos_of_nonneg h₁ hu) h₂).comp z ((hasDerivAt_id' z).add_const u)
    rw [mul_one] at ha
    exact (cosec_deriv h₁ (by linarith)).sub ha
  have ha : AntitoneOn (fun w => cosec w - cosec (w+u)) (Set.Icc x y) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ..)
      (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hd z (interior_subset hz)).hasDerivWithinAt) ?_
    intro z hz
    have hz' : z ∈ Set.Icc x y := interior_subset hz
    exact sub_nonpos.mpr (neg_le_neg (fall_anti (hx.trans_le hz'.1) (le_add_of_nonneg_right hu)
      ((add_le_add_left hz'.2 u).trans_lt hy)))
  exact ha (Set.left_mem_Icc.mpr h) (Set.right_mem_Icc.mpr h) h

def symSum (a u : ℝ) := cosec (a-u) + cosec (a+u)
def symDiff (a u : ℝ) := cosec (a-u) - cosec (a+u)

lemma sum_neg (a u : ℝ) : symSum a (-u) = symSum a u := by
  rw [symSum,symSum,sub_neg_eq_add,← sub_eq_add_neg,add_comm]

lemma diff_neg (a u : ℝ) : symDiff a (-u) = -symDiff a u := by
  rw [symDiff,symDiff,sub_neg_eq_add,← sub_eq_add_neg,neg_sub]

lemma sum_mono (hv : 0 ≤ v) (h : v ≤ u) (hu : u < a) (ha : a ≤ 1/2) :
    symSum a v ≤ symSum a u := by
  have he := move_drop (x := a-u) (y := a+v) (u := u-v) (by linarith) (by linarith)
    (by linarith) (by linarith)
  rw [show a-u+(u-v) = a-v by ring,show a+v+(u-v) = a+u by ring] at he
  unfold symSum
  linarith

lemma diff_mono (hv : -a < v) (h : v ≤ u) (hu : u < a) (ha : a ≤ 1/2) :
    symDiff a v ≤ symDiff a u := by
  have he := move_drop (x := a-u) (y := 1-(a+u)) (u := u-v) (by linarith) (by linarith)
    (by linarith) (by linarith)
  rw [show a-u+(u-v) = a-v by ring,show 1-(a+u)+(u-v) = 1-(a+v) by ring,
    reflect_cosec,reflect_cosec] at he
  unfold symDiff
  linarith

lemma diff_nonneg (hu : 0 ≤ u) (h : u < a) (ha : a ≤ 1/2) :
    0 ≤ symDiff a u := by
  simpa [symDiff] using diff_mono (by linarith) hu h ha

lemma sum_drop (hv : -a < v) (h : v ≤ u) (hu : u < a) (ha : a ≤ 1/2) :
    symSum a u - symSum a v ≤ 2*(cosec (a-u) - cosec (a-v)) := by
  have he := diff_mono hv h hu ha
  unfold symDiff at he
  unfold symSum
  linarith
end
end PolarHeat.PDE
