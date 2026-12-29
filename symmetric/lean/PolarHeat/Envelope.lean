/-
Bounds uniform on a compact range of space points and at inverse
times bounded away from zero. The polynomial loss is at most cubic.
-/
import PolarHeat.Jet
import Mathlib.Tactic.GCongr

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Gaussian
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

def major (a R : ℝ) (k : ℕ) (z : V) : ℝ :=
  (‖z‖ + R) ^ k * envelope a R z

lemma major_sum (L : Submodule ℤ V) [DiscreteTopology L] {a : ℝ}
    (ha : 0 < a) (R : ℝ) (k : ℕ) : Summable fun z : L => major a R k (z : V) := by
  let u := fun i : ℕ => fun z : L => (R ^ (k-i) * k.choose i * exp (a * R ^ 2)) *
    (‖(z : V)‖ ^ i * exp (-(a / 2) * ‖(z : V)‖ ^ 2))
  have hu (i) : Summable (u i) := by
    simpa only [zero_sub, norm_neg, u] using
      (moments L 0 i (half_pos ha)).mul_left (R ^ (k-i) * k.choose i * exp (a * R ^ 2))
  refine (summable_sum (s := range (k+1)) (f := u) (fun i _ => hu i)).congr fun z => ?_
  rw [major, add_pow, sum_mul]
  exact sum_congr rfl fun i _ => by unfold u envelope bell; ring

omit [FiniteDimensional ℝ V]

variable {a s R : ℝ} {x u v z : V}

omit [InnerProductSpace ℝ V] in
lemma bell_mono (h : a ≤ s) (x : V) : bell s x ≤ bell a x := by
  rw [bell, bell, exp_le_exp]
  exact mul_le_mul_of_nonneg_right (neg_le_neg h) (sq_nonneg _)

omit [InnerProductSpace ℝ V] in
lemma shifted (ha : 0 < a) (h : a ≤ s) (hx : ‖x‖ ≤ R) (z : V) (k : ℕ) :
    ‖x - z‖ ^ k * bell s (x - z) ≤ major a R k z := by
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le x z).trans
    (by linarith : ‖x‖ + ‖z‖ ≤ ‖z‖ + R)) _)
    ((bell_mono h _).trans (bell_le ha hx z)) (exp_pos _).le
    (pow_nonneg ((norm_nonneg _).trans ((norm_sub_le x z).trans (by linarith))) _)

lemma inner_bound (hv : ‖v‖ ≤ 1) (x : V) : |⟪x,v⟫| ≤ ‖x‖ :=
  (abs_real_inner_le_norm x v).trans (mul_le_of_le_one_right (norm_nonneg _) hv)

lemma boundA (ha : 0 < a) (hs : a ≤ s) (hx : ‖x‖ ≤ R) (hv : ‖v‖ ≤ 1) (z : V) :
    ‖A s v (x-z)‖ ≤ major a R 1 z := by
  rw [A, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (show 0 < bell s (x-z) from exp_pos _)]
  have H := shifted ha hs hx z 1
  rw [pow_one] at H
  exact (mul_le_mul_of_nonneg_right (inner_bound hv _) (exp_pos _).le).trans H

lemma boundT (ha : 0 < a) (hs : a ≤ s) (hx : ‖x‖ ≤ R) (hv : ‖v‖ ≤ 1) (z : V) :
    ‖T s v (x-z)‖ ≤ major a R 3 z := by
  rw [T, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (show 0 < bell s (x-z) from exp_pos _),
    abs_of_nonneg (sq_nonneg ‖x - z‖)]
  refine le_trans ?_ (shifted ha hs hx z 3)
  rw [pow_succ ‖x-z‖ 2, mul_comm (_ ^ 2) ‖x-z‖]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (inner_bound hv _) (sq_nonneg _))
    (exp_pos _).le


lemma boundB (hs : 0 < s) (hx : ‖x‖ ≤ R) (hv : ‖v‖ ≤ 1) (hu : ‖u‖ ≤ 1) (z : V) :
    ‖B s v u (x-z)‖ ≤ major s R 0 z + 2 * s * major s R 2 z := by
  let w := x - z
  have hp : 0 < bell s w := exp_pos _
  have h1 : |⟪u,v⟫| ≤ 1 := (inner_bound hv u).trans hu
  have h2 : |⟪w,v⟫| * |⟪w,u⟫| ≤ ‖w‖ ^ 2 := by
    rw [sq]
    exact mul_le_mul (inner_bound hv _) (inner_bound hu _) (abs_nonneg _) (norm_nonneg _)
  change ‖B s v u w‖ ≤ _
  rw [B, Real.norm_eq_abs, abs_mul, abs_of_pos hp]
  refine le_trans (mul_le_mul_of_nonneg_right (abs_add_le ..) hp.le) ?_
  rw [abs_neg, abs_mul, abs_mul, abs_of_pos (show 0 < 2 * s by positivity), mul_assoc (2 * s)]
  have he : (|⟪u,v⟫| + 2 * s * (|⟪w,v⟫| * |⟪w,u⟫|)) * bell s w ≤
      (1 + 2 * s * ‖w‖ ^ 2) * bell s w := by gcongr
  apply he.trans
  rw [add_mul, one_mul, mul_assoc (2 * s)]
  exact add_le_add (by simpa [w] using shifted hs le_rfl hx z 0)
    (mul_le_mul_of_nonneg_left (shifted hs le_rfl hx z 2) (by positivity))

lemma boundC (hs : 0 < s) (hx : ‖x‖ ≤ R) (hv : ‖v‖ ≤ 1) (hu : ‖u‖ ≤ 1) (z : V) :
    ‖C s v u (x-z)‖ ≤ 6 * s * major s R 1 z + 4 * s ^ 2 * major s R 3 z := by
  let w := x - z
  have hp : 0 < bell s w := exp_pos _
  have h1 : |⟪u,v⟫| ≤ 1 := (inner_bound hv u).trans hu
  have h2 := inner_bound hv w
  have h3 := inner_bound hu w
  change ‖C s v u w‖ ≤ _
  rw [C, Real.norm_eq_abs, abs_mul, abs_of_pos hp]
  refine le_trans (mul_le_mul_of_nonneg_right (abs_sub ..) hp.le) ?_
  refine le_trans (mul_le_mul_of_nonneg_right
      (add_le_add_left (abs_add_le ..) _) hp.le) ?_
  simp only [abs_mul, abs_pow, abs_of_pos hs, abs_of_nonneg (norm_nonneg u)]
  rw [abs_of_pos (by norm_num : (0:ℝ)<4), abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine le_trans (b := (4 * s * 1 * ‖w‖ + 2 * s * ‖w‖ * 1 ^ 2 +
    4 * s ^ 2 * ‖w‖ * ‖w‖ ^ 2) * bell s w) (by gcongr) ?_
  have e1 := mul_le_mul_of_nonneg_left (shifted hs le_rfl hx z 1)
    (by positivity : 0 ≤ 6 * s)
  have e3 := mul_le_mul_of_nonneg_left (shifted hs le_rfl hx z 3)
    (by positivity : 0 ≤ 4 * s ^ 2)
  unfold w
  linarith only [e1, e3]
end
end PolarHeat.Gaussian
