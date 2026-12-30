/-
Two shortest paths through the same midpoint agree just beyond it by unique short continuation.
-/
import PolarHeat.ExtendSegment

open Set
namespace PolarHeat
noncomputable section

variable {X : Type*} [MetricSpace X] {γ η : ℝ → X} {r : ℝ} {a y : X}

open LocalFlats

set_option maxHeartbeats 500000 in
lemma Segment.right_initial (hg : Segment γ) (he : Segment η) (h₀ : γ 0 = η 0)
    (h₁ : γ 1 = η 1) (hm : γ (1/2) = η (1/2)) (hu : ShortUnique X r)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (hs : t * dist (γ 0) (γ 1) < r) :
    γ ((1+t)/2) = η ((1+t)/2) := by
  have hl : (1-t)/2 ∈ Icc (0:ℝ) 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hh : (1+t)/2 ∈ Icc (0:ℝ) 1 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hc : 1/2 ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
  have hab := advance hg hl hc (by linarith [ht.1])
  have hbc := advance he hc hh (by linarith [ht.1])
  rw [← h₀,← h₁,← hm] at hbc
  apply hu.opposite (γ ((1-t)/2)) (γ (1/2)) _ _ (t/2*dist (γ 0) (γ 1))
  · linarith
  · rw [hab];ring
  · rw [advance hg hc hh (by linarith [ht.1])];ring
  · rw [advance hg hl hh (by linarith [ht.1])];ring
  · rw [hbc]
    ring
  apply le_antisymm
  · linarith [dist_triangle (γ ((1-t)/2)) (γ (1/2)) (η ((1+t)/2))]
  have h := dist_triangle (γ 0) (γ ((1-t)/2)) (η ((1+t)/2))
  have hd := dist_triangle (γ 0) (η ((1+t)/2)) (γ 1)
  have hi := advance he hh (by simp : (1:ℝ) ∈ Icc (0:ℝ) 1) hh.2
  rw [← h₀,← h₁] at hi
  rw [advance hg (by simp) hl hl.1] at h
  linarith

end
end PolarHeat
