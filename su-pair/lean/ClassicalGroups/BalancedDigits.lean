/-
Balanced positional notation. Small signed coefficients give a unique polynomial, including leading zeros.
-/
import ClassicalGroups.IntegralFormula

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.CentralCheck
noncomputable section

open ShortTime

variable {m n i j k w q r : ℕ} {t T : ℝ}

def atReal (x : ℝ) : Coeffs → ℝ
  | [] => 0
  | a::l => (a:ℝ) + x * atReal x l

def head (l : Coeffs) := l.headD 0

theorem head_data {b : ℤ} (hb : 0 < b) {l : Coeffs} (h : bounded b l = true) :
    2*|head l| < b ∧ bounded b l.tail = true ∧
    code b l = head l + b*code b l.tail ∧
    ∀ x, atReal x l = (head l:ℝ) + x*atReal x l.tail := by
  cases l with
  | nil => simp [bounded,head,atReal,code,hb]
  | cons a l => simpa [bounded,head,atReal,code] using h

theorem small_equal {a b d : ℤ} (hd : 0 < d) (ha : 2*|a| < d) (hb : 2*|b| < d)
    (h : a ≡ b [ZMOD d]) : a = b := by
  have hh := Int.modEq_iff_dvd.mp h
  have ht : |b-a| < d := by linarith [abs_sub b a]
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hh (by
    rw [← Nat.cast_lt (α:=ℤ),Int.natCast_natAbs,Int.natCast_natAbs,abs_of_pos hd]
    exact ht)
  exact (sub_eq_zero.mp hz).symm

theorem recover {b : ℤ} (hb : 0 < b) {v : ℕ → ℤ} {l : Coeffs}
    (hl : l.length ≤ n) (hs : bounded b l = true) (hv : ∀ i < n, 2*|v i| < b)
    (he : (∑ i ∈ range n, v i*b^i) ≡ code b l [ZMOD b^n]) (x : ℝ) :
    ∑ i ∈ range n, (v i:ℝ)*x^i = atReal x l := by
  induction n generalizing v l with
  | zero => simp [List.eq_nil_of_length_eq_zero (by omega : l.length = 0),atReal]
  | succ n ih =>
    obtain ⟨ha,hs',hc,hd⟩ := head_data hb hs
    have hc' (v : ℕ → ℤ) : ∑ i ∈ range (n+1), v i*b^i =
        v 0+b*∑ i ∈ range n, v (i+1)*b^i := by
      rw [sum_range_succ',mul_sum,add_comm,pow_zero,mul_one]
      congr 1
      exact sum_congr rfl fun i _ => by rw [pow_succ];ring
    rw [hc',hc,pow_succ'] at he
    have hz : v 0 = head l := by
      apply small_equal hb (hv _ (by omega)) ha
      have h := he.of_dvd (dvd_mul_right b (b^n))
      simpa only [Int.ModEq,Int.add_mul_emod_self_left] using h
    have hh := he.sub (show v 0 ≡ head l [ZMOD b*b^n] from hz ▸ .refl _)
    rw [add_sub_cancel_left,add_sub_cancel_left] at hh
    have h := ih (v:=fun i => v (i+1)) (l:=l.tail) (by simp;omega)
      hs' (fun i hi => hv _ (by omega)) (Int.ModEq.mul_left_cancel' hb.ne' hh)
    rw [hd x,← h,sum_range_succ',mul_sum,add_comm,pow_zero,mul_one,hz]
    congr 1
    exact sum_congr rfl fun i _ => by rw [pow_succ];ring
end
end HeatKernel.FirstFoot.CentralCheck
