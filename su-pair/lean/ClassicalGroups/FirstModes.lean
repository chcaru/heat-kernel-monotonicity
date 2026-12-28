/-
Identify all leading characters and separate them from the constant term.
-/
import ClassicalGroups.TraceProduct

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Spectral
noncomputable section

open Wronskians (Vec)
open Weyl Turns Transitions
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {n k : ℕ} {m : Fin n → ℤ} {u v : Vec n} {t s : ℝ}

theorem base_term (hn : 0 < n) (hu : ∑ i, u i = 0) (ht : 0 < t) :
    summand t u (base n) = 1 := by
  rw [base_rev,permute_summand ht,summand,character_trivial hu,dimension_trivial,
    casimir_trivial hn]
  simp

theorem constant_term (hn : 0 < n) (hu : ∑ i, u i = 0) (c : ℤ) :
    summand t u (fun i => m i+c) = summand t u m := by
  have hd : dimension (fun i => m i+c) = dimension m := by
    rw [← character_origin,← character_origin m,same hn (by simp)]
  rw [summand,summand,hd,same hn hu,energy_shift hn]

theorem first_cost (hn : 2 ≤ n) (hk : k = 1 ∨ k = n-1) :
    casimir (band n k) = first n := by
  rw [band_energy (by omega) (by omega),first]
  rcases hk with rfl|rfl <;> push_cast [Nat.cast_sub (show 1 ≤ n by omega)] <;> ring

def direction (k : ℕ) : ℤ := if k = 1 then -1 else 1

theorem primary_character (hn : 3 ≤ n) (hu : ∑ i, u i = 0) (hk : k = 1 ∨ k = n-1) :
    character u (band n k) = tone (direction k) u * character u (base n) := by
  rcases hk with rfl|rfl
  · exact minus (by omega) hu
  rw [direction,if_neg (by omega)]
  exact plus (by omega) hu

theorem primary_term (hn : 3 ≤ n) (hu : ∑ i, u i = 0) (ht : 0 < t)
    (hk : k = 1 ∨ k = n-1) :
    summand t u (band n k) =
      (n:ℂ)*tone (direction k) u*(exp (-t*first n):ℂ) := by
  have ha : 0 < n := by omega
  have h := base_term ha hu ht
  rw [summand,base_energy ha,mul_zero,exp_zero,Complex.ofReal_one,mul_one] at h
  have hd : dimension (band n k) = (n:ℂ) * dimension (base n) := by
    rw [← character_origin,primary_character hn (by simp) hk,character_origin]
    simp [tone,osc_zero]
  rw [summand,hd,primary_character hn hu hk,first_cost (by omega) hk]
  linear_combination (n:ℂ)*tone (direction k) u*(exp (-t*first n):ℂ) * h

theorem classification (hn : 3 ≤ n) (hi : StrictMono m) (he : casimir m ≤ first n) :
    (∃ c : ℤ, m = fun i => base n i + c) ∨
    ∃ k, (k = 1 ∨ k = n-1) ∧ ∃ c : ℤ, m = fun i => band n k i + c := by
  rcases split_gap hi with ⟨c,hc⟩|⟨k,hk,hl,h⟩
  · exact .inl ⟨c,funext hc⟩
  have hj := (band_inc n k).monotone
  have h0 : 0 < n := by omega
  have hu := expand_ge h0 hj h
  rw [add_sub_cancel] at hu
  rcases band_gap hk hl with hg|⟨hg,hs⟩
  · linarith
  have hr : casimir (band n k+(m-band n k)) ≤ casimir (band n k) := by
    rwa [add_sub_cancel,← hg]
  obtain ⟨c,hc⟩ := rigid h0 hj h hr
  refine .inr ⟨k,by omega,c,funext fun i => ?_⟩
  simpa [add_comm] using sub_eq_iff_eq_add.mp (hc i)
end
end HeatKernel.FirstFoot.Spectral
