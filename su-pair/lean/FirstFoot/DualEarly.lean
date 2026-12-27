/-
An invertible confluent principal matrix supplies an alternating cycle at all small times.
-/
import FirstFoot.DualPair

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace DualHeat

open Gaussian Wronskians ThetaRows Parabolic
open Complex (I)

variable {n m r : ℕ} {a : Sites n} {f : Heat n} {y : ℝ}

theorem early [NeZero n] (hf : Fits f a) (ha : (principal a).det ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Alternates n t (f.eval t) := by
  obtain ⟨v,hv⟩ := nonzero_offset a ha
  let u (j : ℕ) := v+(j:ℝ)/n
  have hn : (0:ℝ) < n := by exact_mod_cast (NeZero.pos n)
  have hs (j : ℕ) : u (j+1) = u j + 1/n := by
    unfold u
    rw [Nat.cast_succ,add_div,add_assoc]
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ j ∈ range n,
      pairing (normalized a t (u j)).det (normalized a t (u (j+1))).det < 0 := by
    rw [Finset.eventually_all]
    intro j _
    have hj : (lead a (u j)).det ≠ 0 := by
      unfold u
      rw [lead_steps]
      exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hv
    apply pairing_limit hj (det_limit a (u j))
    rw [hs,← lead_step]
    exact det_limit _ _
  filter_upwards [hh,self_mem_nhdsWithin] with t h ht
  have ht' := Set.mem_Ioi.mp ht
  refine ⟨fun j => 2*t*u j,?_,fun j hj =>
    ⟨?_,opposite hf ht' _ _ (h j (mem_range.mpr hj))⟩⟩
  · simp only [u,Nat.cast_zero,zero_div,add_zero,div_self hn.ne']
    ring
  simp only [hs]
  exact mul_lt_mul_of_pos_left (lt_add_of_pos_right _ (by positivity)) (by positivity)

theorem early_bank (hn : 0 < m+r) (ha : (principal (sites m y r)).det ≠ 0) : Early m r y := by
  haveI : NeZero (m+r) := ⟨hn.ne'⟩
  exact early (bank_column m (m+r) y r) ha

end DualHeat

end
end HeatKernel.FirstFoot
