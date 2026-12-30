/-
Short continuation in uniform increments identifies the two second halves.
-/
import PolarHeat.FirstContinuation

open Set
namespace PolarHeat
noncomputable section

variable {X : Type*} [MetricSpace X] {γ η : ℝ → X} {r : ℝ} {a y : X}

open LocalFlats

set_option maxHeartbeats 500000 in
lemma Segment.right_continuation (hg : Segment γ) (he : Segment η) (h₀ : γ 0 = η 0)
    (h₁ : γ 1 = η 1) (hm : γ (1/2) = η (1/2)) (hr : 0 < r) (hu : ShortUnique X r) :
    ∀ t ∈ Icc (0:ℝ) 1, γ ((1+t)/2) = η ((1+t)/2) := by
  let D := dist (γ 0) (γ 1)
  obtain ⟨u,hp,-,hs⟩ := scale_step hr D
  refine scaled_induction (P := fun t => γ ((1+t)/2) = η ((1+t)/2)) hp ?_ ?_
  · intro t ht h
    exact hg.right_initial he h₀ h₁ hm hu t ht
      ((mul_le_mul_of_nonneg_right h dist_nonneg).trans_lt hs)
  intro t ht hl ha hb
  have h2 : (1+(t-2*u))/2 ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
  have h3 : (1+(t-u))/2 ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
  have h4 : (1+t)/2 ∈ Icc (0:ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  apply hu.opposite (γ ((1+(t-2*u))/2)) (γ ((1+(t-u))/2)) _ _ (u/2*D)
  · linarith
  · rw [advance hg h2 h3 (by linarith)];unfold D;ring
  · rw [advance hg h3 h4 (by linarith)];unfold D;ring
  · rw [advance hg h2 h4 (by linarith)];unfold D;ring
  · rw [hb,advance he h3 h4 (by linarith),← h₀,← h₁];unfold D;ring
  rw [ha,advance he h2 h4 (by linarith),← h₀,← h₁];unfold D;ring

end
end PolarHeat
