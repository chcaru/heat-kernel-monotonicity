/-
A summable first moment for a mixture of logistic tails.
-/
import FirstFoot.TailsOne
import FirstFoot.LaurentFamily

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section


open IntegerLaw

variable {m : ℕ} {T : ℝ} {Y X d : ℤ → ℝ}

theorem tilt_mono (Y : ℤ → ℝ) (j : ℤ) : Monotone fun x => tiltTerm Y x j := by
  intro x y hxy
  dsimp only [tiltTerm]
  rw [logistic,logistic]
  gcongr

theorem tilt_cost_bound (hr : OrderedLift m T Y) (ht : 0 < T) (x : ℝ) :
    ∑' j, |tiltTerm Y x j| ≤ |(hr.bits ht x).mean| + 2*∑' j, |tiltTerm Y 0 j| := by
  have h0 := (hr.tilt_sum ht 0).abs.hasSum.mul_left 2
  have hx := hr.bits_mean ht x
  rcases le_total 0 x with h|h
  · refine le_trans (hasSum_le ?_ hx.summable.abs.hasSum (hx.add h0))
      (add_le_add_left (le_abs_self _) _)
    intro j
    rw [abs_le]
    have hu := tilt_mono Y j h
    constructor <;> linarith only [hu,neg_le_abs (tiltTerm Y 0 j),abs_nonneg (tiltTerm Y 0 j)]
  refine le_trans (hasSum_le ?_ hx.summable.abs.hasSum (hx.neg.add h0))
    (add_le_add_left (neg_le_abs _) _)
  intro j
  rw [abs_le]
  have hu := tilt_mono Y j h
  constructor <;> linarith only [hu,le_abs_self (tiltTerm Y 0 j),abs_nonneg (tiltTerm Y 0 j)]

theorem tilt_family (hr : OrderedLift m T Y) (ht : 0 < T)
    (hd : Summable d) (hm : Summable fun i => d i * (hr.bits ht (X i)).mean) :
    Laurent.Family (fun i j => d i * tiltTerm Y (X i) j) := by
  let C := 2*∑' j, |tiltTerm Y 0 j|
  have hs (i : ℤ) := (hr.tilt_sum ht (X i)).mul_left (d i)
  apply summable_abs_iff.mp
  refine (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr ⟨fun i => (hs i).abs,?_⟩
  refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => abs_nonneg _)
    ?_ (hm.abs.add (hd.abs.mul_right C))
  intro i
  simp only [abs_mul,tsum_mul_left]
  simpa only [mul_add] using mul_le_mul_of_nonneg_left (tilt_cost_bound hr ht (X i))
    (abs_nonneg (d i))

end
end HeatKernel.FirstFoot
