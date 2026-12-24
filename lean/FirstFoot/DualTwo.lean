/-
The two-site confluent alternant is nonsingular for arbitrary multiplicities.
-/
import FirstFoot.DualPrefix

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace DualHeat

open Gaussian Wronskians ThetaRows Parabolic
open Complex (I)

variable {n d m r : ℕ} {y : ℝ} {x : ℕ → ℂ}

theorem prefix_zero (hs : partialSum x d = 0) (hp : ∀ i, i < d → partialSum x i = 0) :
    ∀ i, i < d+1 → x i = 0 := by
  have hh (j : ℕ) (hj : j ≤ d) : partialSum x j = 0 := by
    rcases hj.eq_or_lt with he|he
    · rwa [he]
    exact hp j he
  intro i hi
  cases i with
  | zero => simpa [partialSum] using hh 0 (by omega)
  | succ j =>
    have he := hh (j+1) (by omega)
    rw [show partialSum x (j+1) = partialSum x j + x (j+1) from sum_range_succ x _,
      hh j (by omega),zero_add] at he
    exact he

theorem two_sites (hr : rotor y ≠ 1)
    (h : Vanish n (m+r) x 0 m) (k : Vanish n (m+r) x y r) :
    ∀ i, i < m+r → x i = 0 := by
  induction m generalizing x with
  | zero =>
    simp only [zero_add] at k ⊢
    exact single_site k
  | succ m ih =>
    rw [Nat.succ_add] at h k ⊢
    have hs := vanishing_sum h
    exact prefix_zero hs (ih (prefix_origin h) (prefix_other hs hr k))

theorem covers_zero (m r : ℕ) (y : ℝ) (k : ℕ) (hk : k < m) :
    ∃ j, (sites m y r).y j = 0 ∧ (sites m y r).r j = k := by
  induction r with
  | zero =>
    exact ⟨⟨m-1-k,by omega⟩,rfl,by simp [sites,consecutive]; omega⟩
  | succ r ih =>
    obtain ⟨j,hj,hr⟩ := ih
    exact ⟨j.succ,by simp [sites,hj,hr]⟩

theorem covers_turn (m r : ℕ) (y : ℝ) (k : ℕ) (hk : k < r) :
    ∃ j, (sites m y r).y j = y ∧ (sites m y r).r j = k := by
  induction r with
  | zero => omega
  | succ r ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with he|he
    · obtain ⟨j,hj,hr⟩ := ih he
      exact ⟨j.succ,by simp [sites,hj,hr]⟩
    exact ⟨0,by simp [sites,he]⟩

end DualHeat

end
end HeatKernel.FirstFoot
