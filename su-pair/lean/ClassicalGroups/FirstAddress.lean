/-
The selected blocks contain exactly the charge-one configurations of a specified squared norm.
-/
import ClassicalGroups.Addresses

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.CentralCheck
noncomputable section

open ShortTime

variable {m n i j k w q r : ℕ} {t T : ℝ}

namespace Plan
variable {p : Plan}

def accepts (p : Plan) := decide (8 ≤ p.M) && decide (p.M % 2 = 0) &&
  decide (p.dimension ≤ 13) && decide (p.R ≤ 31) &&
  decide (p.dimension*(p.R+2) < (2*p.M-1)^2)

theorem addresses (hp : p.accepts = true) (hr : r ≤ p.R) (ho : r%2 = 1)
    (v : Spin p.m) :
    address p.M v = p.M*r+1 ↔ energy (unpack v) = r ∧ ∑ i, unpack v i = 1 := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,dimension] at hp
  obtain ⟨⟨⟨⟨hm,he⟩,hn⟩,_⟩,hw⟩ := hp
  rw [← Nat.cast_inj (R:=ℤ),address_eq (by omega),Nat.cast_add,Nat.cast_mul,Nat.cast_one]
  constructor
  · intro ha
    have hs : (∑ i, unpack v i)^2 ≤ ↑(p.m+1:ℕ) * energy (unpack v) := by
      simpa [energy] using sq_sum_le_card_mul_sum_sq (s:=univ) (f:=unpack v)
    have he' : (p.M:ℤ) % 2 = 0 := by omega
    have hl := congrArg (fun z : ℤ => z%2) ha
    simp only [Int.add_emod,Int.mul_emod,he',zero_mul,Int.zero_emod,zero_add,Int.emod_emod] at hl
    have hpa := parity (unpack v)
    unfold Int.ModEq at hpa
    have hu : ((p.m+1:ℕ):ℤ)*((r:ℤ)+2) < (2*(p.M:ℤ)-1)^2 := by
      have hz := lt_of_le_of_lt (Nat.mul_le_mul_left (p.m+1) (Nat.add_le_add_right hr 2)) hw
      rw [← show ((2*p.M-1:ℕ):ℤ) = 2*(p.M:ℤ)-1 by omega]
      exact_mod_cast hz
    exact separate (by positivity) (by omega) (by omega) hu hs ha (by omega)
  rintro ⟨a,b⟩
  rw [a,b]

end Plan

theorem slot_real (hq : q ≤ 16) (r : ℕ) (k : ℤ) :
    slotEval T q r k = den q * B q r (k:ℝ) T := by
  rw [slot_eval T hq,entry_eq hq]

theorem step_eq (j : Fin (m+1)) (h : ℕ) :
    height h j.rev = (if j = 0 then m+h else EdgeJets.index m j) := by
  cases j using Fin.cases with
  | zero => simp [height,last]
  | succ j =>
    simp only [height,last,Fin.val_rev,Fin.val_succ,Fin.succ_ne_zero,if_false,EdgeJets.index,
      Fin.cons_succ,Wronskians.consecutive]
    split <;> omega
end
end HeatKernel.FirstFoot.CentralCheck
