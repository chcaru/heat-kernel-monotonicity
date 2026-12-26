/-
Absolute convergence for the periodic force and its two half-series.
-/
import FirstFoot.Periodize
import FirstFoot.Response

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Interlace

def images (T x : ℝ) (k : ℤ) := force (x+k*(2*T))

variable {T x y h k : ℝ}

def side (T x : ℝ) (i : ℕ) := force (x+i*(2*T))

theorem side_sum (hx : 0 < x) (ht : 0 < T) : Summable (side T x) := by
  have hc : Summable fun i : ℕ => (exp (-(2*T)))^i * force x :=
    (summable_geometric_of_lt_one (exp_pos _).le
      (exp_lt_one_iff.mpr (by linarith))).mul_right _
  have hn (i : ℕ) : 0 ≤ (i:ℝ)*(2*T) := by positivity
  apply Summable.of_nonneg_of_le _ _ hc
  · exact fun i => (force_pos (add_pos_of_pos_of_nonneg hx (hn i))).le
  intro i
  have hi := force_exp_decay hx (le_add_of_nonneg_right (hn i))
  rw [add_sub_cancel_left] at hi
  rw [← exp_nat_mul, mul_neg,exp_neg,le_inv_mul_iff₀ (exp_pos _)]
  exact hi

theorem int_parts {f : ℤ → ℝ} {a b : ℝ}
    (ha : HasSum (fun i : ℕ => f i) a)
    (hb : HasSum (fun i : ℕ => f (-(i:ℤ)-1)) b) : HasSum f (a+b) := by
  have he := ha.int_rec hb
  refine he.congr_fun ?_
  rintro (i|i)
  · rfl
  change f (Int.negSucc i) = f (-(i:ℤ)-1)
  congr 1
  omega

theorem second (T x : ℝ) (i : ℕ) :
    images T x (-(i:ℤ)-1) = -side T (2*T-x) i := by
  unfold images side
  rw [← force_neg]
  push_cast
  congr 1
  ring

theorem parts (hx : 0 < x) (hx' : x < 2*T) :
    HasSum (images T x) ((∑' i, side T x i) - ∑' i, side T (2*T-x) i) := by
  have ht : 0 < T := by linarith
  rw [sub_eq_add_neg]
  apply int_parts
  · exact (side_sum hx ht).hasSum.congr_fun (by intro i; simp only [images,side,Int.cast_natCast])
  · exact (side_sum (sub_pos.mpr hx') ht).hasSum.neg.congr_fun
      (fun i => second T x i)

end Interlace

end
end HeatKernel.FirstFoot
