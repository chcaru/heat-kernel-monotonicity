/-
Finite truncations, their support and the signs forced by the missing central coefficient.
-/
import FirstFoot.RayBits

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace RayCount

open IntegerLaw Laurent Contour

def rangeBound (p : IntegerLaw) (l r : ℤ) : Prop :=
  ∀ k, p.mass k ≠ 0 → l ≤ k ∧ k ≤ r

theorem rangeBound.plus {p q : IntegerLaw} {l r u v : ℤ} (hp : rangeBound p l r)
    (hq : rangeBound q u v) : rangeBound (p.plus q) (l+u) (r+v) := by
  intro k hk
  by_contra h
  apply hk
  refine (p.plus_sum q k).unique (hasSum_zero.congr_fun fun j => ?_)
  by_cases hj : p.mass j = 0
  · rw [hj,zero_mul]
  by_cases hw : q.mass (k-j) = 0
  · rw [hw,mul_zero]
  have := hp j hj
  have := hq (k-j) hw
  omega

variable {U : ℤ → ℝ} {n : ℕ} {c : ℝ} {p : IntegerLaw}

theorem bit_range {a : ℝ} (ha : 0 < a) : rangeBound (bern ha) 0 1 := by
  intro k hk
  simp only [bern,bit] at hk
  split_ifs at hk <;> first | omega | contradiction

theorem pair_range (U : ℤ → ℝ) (c : ℝ) (i : ℕ) : rangeBound (pair U c i) (-1) 1 := by
  have h : rangeBound (bern (exp_pos (leftArg U c i))).flip (-1) 0 := by
    intro k hk
    have := bit_range (exp_pos (leftArg U c i)) (-k) hk
    omega
  exact (bit_range (exp_pos (rightArg U c i))).plus h

theorem trunc_range (U : ℤ → ℝ) (c : ℝ) (n : ℕ) : rangeBound (trunc U c n) (-n) n := by
  induction n with
  | zero => simp [trunc,partialLaw,rangeBound,point]
  | succ n ih =>
    simpa only [Nat.cast_succ,neg_add,trunc,partialLaw] using ih.plus (pair_range U c n)

theorem trunc_pf (U : ℤ → ℝ) (c : ℝ) (n : ℕ) : PF (trunc U c n) := by
  induction n with
  | zero => exact PF.point
  | succ n ih => exact ih.plus ((pf_bern _).plus (pf_bern _).flip)

theorem pair_one (U : ℤ → ℝ) (c : ℝ) (n : ℕ) : 0 < (pair U c n).mass 1 := by
  apply lt_of_lt_of_le _ ((bern (exp_pos (rightArg U c n))).plus_lower
    (bern (exp_pos (leftArg U c n))).flip 1 0)
  simp [bern,bit,IntegerLaw.flip]
  positivity

theorem trunc_zero (U : ℤ → ℝ) (c : ℝ) (n : ℕ) : 0 < (trunc U c n).mass 0 := by
  induction n with
  | zero => simp [trunc,partialLaw,point]
  | succ n ih =>
    refine zero_plus ih (zero_plus (bern_zero _) ?_)
    simpa [IntegerLaw.flip] using bern_zero (exp_pos (leftArg U c n))

theorem trunc_one (U : ℤ → ℝ) (c : ℝ) (hn : 0 < n) : 0 < (trunc U c n).mass 1 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact lt_of_lt_of_le (mul_pos (trunc_zero U c i) (pair_one U c i))
    ((trunc U c i).plus_lower _ 0 1)

theorem Tails.one (h : Tails U) (c : ℝ) : 0 < (h.law c).mass 1 := by
  rw [law,(h.active c).take_out 0]
  exact lt_of_lt_of_le (mul_pos (pair_one U c 0) ((h.active c).omit 0).mass_zero)
    ((pair U c 0).plus_lower _ 1 0)

def ratio (p : IntegerLaw) := p.mass 0 / p.mass 1
def root (p : IntegerLaw) (c : ℝ) := c + log (ratio p)
def diff (p : IntegerLaw) (a : ℝ) (k : ℤ) := p.mass k - a * p.mass (k+1)
def window (n : ℕ) := (Finset.Icc (-(n:ℤ)-1) (n:ℤ)).erase 0

theorem central_zero (ho : 0 < p.mass 1) : diff p (ratio p) 0 = 0 := by
  rw [diff,ratio,zero_add,div_mul_cancel₀ _ ho.ne',sub_self]

theorem aligned_diff (hp : PF p) (ho : 0 < p.mass 1) (c : ℝ) (i : ℤ) :
    aligned (stretch (-c) (diff p (ratio p))) i := by
  have hm := hp (-1) 0 (by decide)
  simp only [sub_neg_eq_add,sub_zero] at hm
  unfold aligned stretch diff ratio
  rw [div_mul_eq_mul_div]
  constructor
  · intro hi
    refine mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (sub_nonpos.mpr ((le_div_iff₀ ho).mpr ?_))
    simpa only [zero_add,mul_comm] using hm i 0 hi
  intro hi
  refine mul_nonneg (exp_pos _).le (sub_nonneg.mpr ((div_le_iff₀ ho).mpr ?_))
  simpa only [zero_add,mul_comm] using hm 0 i hi

theorem outside (U : ℤ → ℝ) (c : ℝ) (hn : 0 < n) (k : ℤ) (hk : k ∉ window n) :
    diff (trunc U c n) (ratio (trunc U c n)) k = 0 := by
  by_cases h : k = 0
  · subst k
    exact central_zero (trunc_one U c hn)
  simp only [window,mem_erase,mem_Icc] at hk
  have he (j : ℤ) (hj : j = k ∨ j = k+1) : (trunc U c n).mass j = 0 := by
    by_contra ha
    have := trunc_range U c n j ha
    omega
  rw [diff,he k (.inl rfl),he _ (.inr rfl),mul_zero,sub_zero]

end RayCount

end
end HeatKernel.FirstFoot
