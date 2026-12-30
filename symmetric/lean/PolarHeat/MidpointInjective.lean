/-
A minimizing geodesic between fixed endpoints is determined by its midpoint.
-/
import PolarHeat.RightContinuation

open Set
namespace PolarHeat
noncomputable section

variable {X : Type*} [MetricSpace X] {γ η : ℝ → X} {r : ℝ} {a y : X}

open LocalFlats

lemma Segment.reflected (h : Segment γ) : Segment (fun s => γ (1-s)) := by
  have H (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      1-x ∈ Icc (0:ℝ) 1 := ⟨by linarith [hx.2],by linarith [hx.1]⟩
  intro a ha b hb
  dsimp
  rw [h _ (H a ha) _ (H b hb),show 1-a-(1-b) = b-a by ring,abs_sub_comm,
    sub_zero,sub_self,dist_comm (γ 1) (γ 0)]

lemma Segment.midpoint_unique (hg : Segment γ) (he : Segment η) (h₀ : γ 0 = η 0)
    (h₁ : γ 1 = η 1) (hm : γ (1/2) = η (1/2)) (hr : 0 < r) (hu : ShortUnique X r) :
    EqOn γ η (Icc (0:ℝ) 1) := by
  intro t ht
  rcases le_total (1/2) t with ht' | ht'
  · have hd := hg.right_continuation he h₀ h₁ hm hr hu (2*t-1)
      ⟨by linarith,by linarith [ht.2]⟩
    rwa [show (1 + (2*t-1))/2 = t by ring] at hd
  have hd := hg.reflected.right_continuation he.reflected
    (by simpa using h₁) (by simpa using h₀) (by
      simpa only [show (1:ℝ) - 1/2 = 1/2 by ring] using hm)
    hr hu (1-2*t) ⟨by linarith,by linarith [ht.1]⟩
  rwa [show 1-(1+(1-2*t))/2 = t by ring] at hd

end
end PolarHeat
