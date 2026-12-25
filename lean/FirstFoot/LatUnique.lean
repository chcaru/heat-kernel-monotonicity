/-
Every proper subsegment uniquely minimizes the norm against nonzero integer shifts.
-/
import FirstFoot.LatInverse

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Lattice

open ThetaRows Gaussian Wronskians Laurent Contour Sampling

open Radial

variable {n : ℕ} {u : Vec n} {s : ℝ}

def unique (u : Vec n) : Prop :=
  (∑ i, u i) = 0 ∧ ∀ k : Fin n → ℤ, (∑ i, k i) = 0 → k ≠ 0 →
    normSq u < normSq (move u k)

theorem separation (hu : minimal u) (hs : 0 ≤ s) (w : Fin n → ℤ) (hw : ∑ i, w i = 0) :
    (1-s) * (∑ i, (w i:ℝ)^2) ≤ normSq (move (s • u) w) - normSq (s • u) := by
  have he : normSq (move (s • u) w) - normSq (s • u) =
      s*(normSq (move u w) - normSq u) + (1-s)*(∑ i, (w i:ℝ)^2) := by
    simp only [normSq,move,Pi.smul_apply,smul_eq_mul,← sum_sub_distrib,mul_sum,
      ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [he]
  exact le_add_of_nonneg_left (mul_nonneg hs (sub_nonneg.mpr (hu.2 w hw)))

theorem unique_inside (hu : minimal u) (hs : 0 ≤ s) (hv : s < 1) :
    unique (s • u) := by
  constructor
  · simp only [Pi.smul_apply,smul_eq_mul,← mul_sum,hu.1,mul_zero]
  intro k hk hn
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  change k i ≠ 0 at hi
  have hh : 0 < ∑ j, (k j:ℝ)^2 := sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i,mem_univ _,sq_pos_of_ne_zero (by exact_mod_cast hi)⟩
  exact sub_pos.mp ((mul_pos (sub_pos.mpr hv) hh).trans_le (separation hu hs k hk))

theorem minimal_neg (hu : minimal u) : minimal (-u) := by
  refine ⟨by simp [sum_neg_distrib,hu.1],fun w hw => ?_⟩
  have he := hu.2 (-w) (by simp [sum_neg_distrib,hw])
  have hh (i : Fin n) : -u i+w i = -(u i + -(w i:ℝ)) := by ring
  simpa only [normSq,Pi.neg_apply,Int.cast_neg,hh,neg_sq] using he

end Lattice

end
end HeatKernel.FirstFoot
