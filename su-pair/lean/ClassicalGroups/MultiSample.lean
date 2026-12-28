/-
Balanced recovery using the product of the sample arguments as coefficient bound.
-/
import ClassicalGroups.IntegerSamples

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.CentralCheck
noncomputable section

open ShortTime

variable {m n i j k w q r : ℕ} {t T : ℝ}

theorem many {b : ℤ} {v : ℕ → ℤ} {l : Coeffs} {z : ℕ → ℤ}
    (hb : 0 < b) (hz : Function.Injective z) (hp : ∀ k, 0 < z k)
    (hM : b ≤ ∏ k ∈ range m, z k)
    (hl : l.length ≤ n) (hs : bounded b l = true) (hv : ∀ i < n, 2*|v i| < b)
    (he : ∀ k < m, ∑ i ∈ range n, v i*z k^i = code (z k) l) (x : ℝ) :
    ∑ i ∈ range n, (v i:ℝ)*x^i = atReal x l := by
  induction n generalizing v l with
  | zero => simp [List.eq_nil_of_length_eq_zero (by omega : l.length = 0),atReal]
  | succ n ih =>
    obtain ⟨ha,hs',_,hd⟩ := head_data hb hs
    have hz' := small_equal (hb.trans_le hM) ((hv 0 (by omega)).trans_le hM)
      (ha.trans_le hM) (origin hz he)
    have hh (k : ℕ) (hk : k < m) : ∑ i ∈ range n, v (i+1)*z k^i = code (z k) l.tail := by
      have h := he k hk
      have h' : code (z k) l = head l + z k*code (z k) l.tail := by
        cases l <;> simp [code,head]
      rw [h',sum_range_succ',pow_zero,mul_one,add_comm,hz'] at h
      apply mul_left_cancel₀ (hp k).ne'
      rw [mul_sum,← add_left_cancel h]
      exact sum_congr rfl fun i _ => by rw [pow_succ];ring
    have h := ih (v:=fun i => v (i+1)) (l:=l.tail) (by simp;omega)
      hs' (fun i hi => hv _ (by omega)) hh
    rw [hd x,← h,sum_range_succ',mul_sum,add_comm,pow_zero,mul_one,hz']
    congr 1
    exact sum_congr rfl fun i _ => by rw [pow_succ];ring

namespace Plan
variable (p : Plan)

theorem positive : 0 < p.base := by unfold base;positivity

theorem trial_base (i : ℕ) : (p.trial i).base = p.base*2^i := by rw [trial,base,base,pow_add]

theorem separated : Function.Injective (fun i => (p.trial i).base) := by
  apply StrictMono.injective
  intro i j hij
  dsimp
  rw [trial_base,trial_base]
  exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (by norm_num) hij) p.positive

theorem trial_product : p.base^p.samples ≤ ∏ i ∈ range p.samples, (p.trial i).base := by
  rw [← card_range p.samples,← prod_const,card_range]
  refine prod_le_prod (fun _ _ => p.positive.le) fun i _ => ?_
  rw [trial_base]
  exact le_mul_of_one_le_right p.positive.le (one_le_pow₀ (by norm_num))

end Plan
end
end HeatKernel.FirstFoot.CentralCheck
