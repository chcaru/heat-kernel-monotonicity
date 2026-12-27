/-
The defect away from a tie is proportional to the displacement difference.
-/
import FirstFoot.GapGain

open Finset Real

namespace HeatKernel.FirstFoot
noncomputable section

namespace GapOrder

variable {d : ℝ} {i j k : ℤ} {X Y : ℤ → ℝ}

theorem near_cost (hd : 0 < d) (hs : Separated X d) (hx : StrictMono X)
    (hm : Monotone (step X Y)) (hij : i ≤ j) :
    drop (X j-X i) (step X Y j-step X Y i) ≤
    cap d i j * (step X Y j-step X Y i) := by
  rcases hij.eq_or_lt with rfl|h
  · simp [drop]
  simpa [drop] using
    drop_cap hd hs hx h (a := 0) le_rfl (sub_nonneg.mpr (hm h.le)) (le_refl _)

theorem nonneg (hd : 0 < d) (hs : Separated X d) (hx : StrictMono X)
    (hm : Monotone (step X Y)) (hij : i < j) (k : ℤ) :
    0 ≤ remainder X Y d i j k := by
  rcases lt_or_ge k i with h|h
  · apply le_trans _ (gain_bound hd hs hx hm hij h)
    exact sub_nonneg.mpr (Pressure.frozen (sub_pos.mpr (hx h))
      (sub_le_sub (hx hij).le le_rfl) (sub_nonneg.mpr (hm h.le)))
  rcases lt_or_ge j k with h'|h'
  · exact far_right hd hs hx hm hij h'
  have h₁ := near_cost hd hs hx hm h
  have h₂ := near_cost hd hs hx hm h'
  rw [cap_eq d k j] at h₂
  rw [remainder,kick_right X Y i,kick_left X Y j]
  linarith only [h₁,h₂,
    mul_nonneg (cap_pos d i k).le (sub_nonneg.mpr (hm h')),
    mul_nonneg (cap_pos d j k).le (sub_nonneg.mpr (hm h))]

theorem gain_sum {F G : ℤ → ℝ} (hd : 0 < d) (hs : Separated X d) (hx : StrictMono X)
    (hm : Monotone (step X Y)) (hf : ForceLaw X F) (hg : ForceLaw Y G)
    (hij : i < j) (hk : k < i) :
    gain X i j k (step X Y i-step X Y k) ≤
    step F G i-step F G j +
      (responseCoeff d * controlSum d i+responseCoeff d * controlSum d j)*
        (step X Y j-step X Y i) := by
  have hh (l : ℤ) : HasSum (kick X Y l) (step F G l) := (hg l).sub (hf l)
  have ht := ((hh i).sub (hh j)).add
    (((cap_sum hd i).add (cap_sum hd j)).mul_right (step X Y j-step X Y i))
  apply le_trans (gain_bound hd hs hx hm hij hk)
  rw [← ht.tsum_eq]
  exact ht.summable.le_tsum k (fun l _ => nonneg hd hs hx hm hij l)

end GapOrder

end
end HeatKernel.FirstFoot
