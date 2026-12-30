/-
The global point symmetries of a noncompact cover descend by uniqueness of metric continuation.
-/
import PolarHeat.PointReflections

open Filter Set Metric Function
open scoped Topology

namespace PolarHeat.Riemann
noncomputable section

variable {A X : Type} [MetricSpace A] [MetricSpace X]
    {p : A → X} {S : A → A ≃ᵢ A}

namespace PointReflections
variable (h : PointReflections S)
include h

theorem respects (c₀ : Covering p) (T : Symmetries X) (a b : A) :
    p (S a b) = T.flip (p a) (p b) := by
  obtain ⟨r,hr,hl,_⟩ := c₀.charts
  obtain ⟨s,hS,hs₀⟩ := h.local_reverse
  let d := min s (min r T.r)/2
  have hT := T.positive
  have hd : 0 < d := by unfold d;positivity
  have hs : 2*d ≤ s := by unfold d;linarith [min_le_left s (min r T.r)]
  have hl' : 2*d ≤ min r T.r := by unfold d;linarith [min_le_right s (min r T.r)]
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hl'
  suffices p ∘ S a = T.flip (p a) ∘ p from congrFun this b
  apply LocalMetric.unique c₀.upstairs hd (T.unique.shrink (show d ≤ T.r by linarith)) _ _ a
  · intro c hc
    simp only [Function.comp_apply]
    symm
    apply T.reverse
    · rw [hl _ _ (show dist a c < r by linarith)];linarith
    · rw [hl _ _ (show dist a c < r by linarith),hl _ _
        (show dist a (S a c) < r by rw [h.center];linarith),h.center]
    have he := hs₀ a c (by linarith)
    rw [hl _ _ (show dist a c < r by linarith),
      hl _ _ (show dist c (S a c) < r by linarith),he]
  · intro x y he
    rw [Function.comp_apply,Function.comp_apply,
      hl _ _ (by rw [(S _).dist_eq];linarith),(S _).dist_eq]
  intro x y he
  rw [Function.comp_apply,Function.comp_apply,(T.isometry _).dist_eq,hl x y (by linarith)]

end PointReflections
end
end PolarHeat.Riemann
