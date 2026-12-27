/-
Integer labels for reflections through a/2. The signed radius is extended
to the entire integer line. Translating by a period adds 2T to it and
leaves the center unchanged.
-/
import FirstFoot.Periodize
import FirstFoot.Response

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

def representatives (n : ℕ) (a : ℤ) : Finset ℤ := Icc ((a+1)/2) ((a+n)/2)

theorem mem_reps {n : ℕ} {a k : ℤ} :
    k ∈ representatives n a ↔ a ≤ 2*k ∧ 2*k ≤ a+n := by
  rw [representatives, mem_Icc]
  omega

def pairCenter (X : ℤ → ℝ) (a k : ℤ) := (X k + X (a-k)) / 2
def pairRadius (X : ℤ → ℝ) (a k : ℤ) := (X k - X (a-k)) / 2

def pull (X : ℤ → ℝ) (a i k : ℤ) :=
  response (pairCenter X a i - pairCenter X a k) (pairRadius X a k - pairRadius X a i)

variable {n : ℕ} {T : ℝ} {X F : ℤ → ℝ} {a i j k : ℤ}

theorem center_reflect (X : ℤ → ℝ) (a k : ℤ) :
    pairCenter X a (a-k) = pairCenter X a k := by
  simp [pairCenter, add_comm]

theorem radius_reflect (X : ℤ → ℝ) (a k : ℤ) :
    pairRadius X a (a-k) = -pairRadius X a k := by
  unfold pairRadius
  rw [sub_sub_cancel]
  ring

namespace OrderedLift

theorem center_shift (hr : OrderedLift n T X) (a k : ℤ) :
    pairCenter X a (k+n) = pairCenter X a k := by
  unfold pairCenter
  rw [hr.shift, ← sub_sub, hr.shift_sub]
  ring

theorem radius_shift (hr : OrderedLift n T X) (a k : ℤ) :
    pairRadius X a (k+n) = pairRadius X a k + 2*T := by
  unfold pairRadius
  rw [hr.shift, ← sub_sub, hr.shift_sub]
  ring

theorem radius_strict (hr : OrderedLift n T X) (a : ℤ) : StrictMono (pairRadius X a) := by
  intro i j h
  unfold pairRadius
  linarith only [hr.strict h, hr.strict (show a-j < a-i by omega)]

theorem radius_mem (hr : OrderedLift n T X) (hi : i ∈ representatives n a) :
    0 ≤ pairRadius X a i ∧ pairRadius X a i ≤ T := by
  rw [mem_reps] at hi
  have h := hr.strict.monotone (show i ≤ a-i+n by omega)
  rw [hr.shift] at h
  unfold pairRadius
  constructor <;> linarith only [h, hr.strict.monotone (show a-i ≤ i by omega)]

theorem separate (hr : OrderedLift n T X) (a : ℤ) (h : i ≠ j) :
    |pairCenter X a i - pairCenter X a j| < |pairRadius X a j - pairRadius X a i| := by
  rcases lt_or_gt_of_ne h with hij|hij
  · rw [abs_of_pos (sub_pos.mpr (hr.radius_strict a hij))]
    unfold pairCenter pairRadius
    exact abs_lt.mpr (by constructor <;>
      linarith only [hr.strict hij, hr.strict (show a-j < a-i by omega)])
  · rw [abs_of_neg (sub_neg.mpr (hr.radius_strict a hij))]
    unfold pairCenter pairRadius
    exact abs_lt.mpr (by constructor <;>
      linarith only [hr.strict hij, hr.strict (show a-i < a-j by omega)])

theorem pull_nonneg (hr : OrderedLift n T X) (h : pairCenter X a k ≤ pairCenter X a i) :
    0 ≤ pull X a i k := by
  by_cases he : i = k
  · subst i
    simp [pull, response]
  exact response_nonneg (sub_nonneg.mpr h) ((le_abs_self _).trans_lt (hr.separate a he))

theorem pull_nonpos (hr : OrderedLift n T X) (h : pairCenter X a i ≤ pairCenter X a k) :
    pull X a i k ≤ 0 := by
  have he : pull X a i k = -pull X a k i := by
    unfold pull
    rw [← response_odd, neg_sub, ← response_even (pairCenter X a i-pairCenter X a k)
      (pairRadius X a i-pairRadius X a k), neg_sub]
  rw [he]
  exact neg_nonpos.mpr (hr.pull_nonneg h)

end OrderedLift

def reverseLabel (a : ℤ) : ℤ ≃ ℤ :=
  ⟨fun i => a-i, fun i => a-i, fun _ => sub_sub_cancel _ _, fun _ => sub_sub_cancel _ _⟩

theorem pull_eq (X : ℤ → ℝ) (a i k : ℤ) :
    pull X a i k = force (X k-X i) + force (X (a-k)-X (a-i)) := by
  rw [pull, response, sub_eq_add_neg (force _) (force _), ← force_neg]
  unfold pairCenter pairRadius
  congr 2 <;> ring

theorem ForceLaw.center (hf : ForceLaw X F) (a i : ℤ) :
    HasSum (pull X a i) (2 * pairCenter F a i) := by
  have h := ((reverseLabel a).hasSum_iff.mpr (hf (a-i)))
  rw [pairCenter, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  refine ((hf i).add h).congr_fun fun k => ?_
  exact pull_eq X a i k

end
end HeatKernel.FirstFoot
