/-
The law with Bernoulli odds a and its order-two minors.
-/
import FirstFoot.Likelihood
import FirstFoot.MomentSize

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace IntegerLaw

def bit (a : ℝ) (j : ℤ) := if j = 0 then 1/(1+a) else if j = 1 then a/(1+a) else 0

theorem bit_eval (a : ℝ) (w : ℤ → ℝ) :
    HasSum (fun j => bit a j * w j) (1/(1+a)*w 0+a/(1+a)*w 1) := by
  have h := (hasSum_ite_eq (0:ℤ) (1/(1+a)*w 0)).add (hasSum_ite_eq (1:ℤ) (a/(1+a)*w 1))
  refine h.congr_fun fun j => ?_
  by_cases h0 : j = 0
  · simp [bit,h0]
  by_cases h1 : j = 1 <;> simp [bit,h0,h1]

variable {a b : ℝ}

theorem bit_mass (ha : 0 < a) : HasSum (bit a) 1 := by
  have h := bit_eval a (fun _ => 1)
  simpa only [mul_one,← add_div,div_self (show 1+a ≠ 0 by positivity)] using h

theorem bit_mean (a : ℝ) : HasSum (fun j : ℤ => j*bit a j) (a/(1+a)) := by
  have h := bit_eval a (fun j => (j:ℝ))
  simpa only [Int.cast_zero,Int.cast_one,mul_zero,zero_add,mul_one,zero_mul,one_mul,mul_comm] using h

def bern (ha : 0 < a) : IntegerLaw where
  mass := bit a
  positive j := by unfold bit; split_ifs <;> positivity
  probability := bit_mass ha
  integrable := (bit_mean a).summable

theorem bern_zero (ha : 0 < a) : 0 < (bern ha).mass 0 := by
  change 0 < bit a 0
  rw [bit,if_pos rfl]
  positivity

theorem mean_bern (ha : 0 < a) : (bern ha).mean = a/(1+a) := (bit_mean a).tsum_eq

theorem size_bern (ha : 0 < a) : (bern ha).size = a/(1+a) := by
  refine (bern ha).size_sum.unique ((bit_mean a).congr_fun fun j => ?_)
  by_cases h0 : j = 0
  · simp [h0]
  by_cases h1 : j = 1 <;> simp [bern,bit,h0,h1]

theorem size_bern_le (ha : 0 < a) : (bern ha).size ≤ a := by
  rw [size_bern]
  exact div_le_self ha.le (by linarith)

theorem pf_bern (ha : 0 < a) : PF (bern ha) := by
  intro k l hkl i j hij
  dsimp only
  have h (t : ℤ) (ht : t ≠ 0 ∧ t ≠ 1) : (bern ha).mass t = 0 := by
    simp [bern, bit,ht.1,ht.2]
  have hl : (bern ha).mass (j-k) = 0 ∨ (bern ha).mass (i-l) = 0 := by
    by_cases hv : j-k ≠ 0 ∧ j-k ≠ 1
    · exact Or.inl (h _ hv)
    exact Or.inr (h _ (by omega))
  have hn := mul_nonneg ((bern ha).positive (i-k)) ((bern ha).positive (j-l))
  rcases hl with hz|hz
  · rwa [hz,zero_mul]
  rwa [hz,mul_zero]

theorem match_bern (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) :
    Matched (bern ha) (bern hb) := by
  refine ⟨pf_bern ha,pf_bern hb,?_⟩
  intro i j hij
  by_cases ht : i = 0 ∧ j = 1
  · rw [ht.1,ht.2]
    norm_num [bern,bit]
    field_simp
    exact hab
  have h : (bern ha).mass j * (bern hb).mass i = 0 := by
    simp only [bern,bit]
    split_ifs <;> first | omega | ring
  rw [h]
  exact mul_nonneg ((bern ha).positive _) ((bern hb).positive _)

end IntegerLaw

end
end HeatKernel.FirstFoot
