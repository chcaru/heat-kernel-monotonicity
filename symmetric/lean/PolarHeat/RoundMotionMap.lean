/-
Point symmetries descend to isometric involutions under the quotient distance formula.
-/
import PolarHeat.SpherePointSymmetry
import PolarHeat.RoundManifold

open Filter Real Module Submodule
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Round
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {x y : UnitVec E} {a b : Pair E} {r ρ : ℝ}

variable {X : Type} [MetricSpace X] {p : Pair E → X}

namespace Projection
variable (h : Projection r ρ p)
include h

def reflect (a : Pair E) (y : X) := p (flip a (Frames.rep h y))

lemma reflect_apply (a b : Pair E) : h.reflect a (p b) = p (flip a b) := by
  unfold reflect
  rcases (h.fiber _ _).mp (Frames.represents h (p b)) with he|he
  · rw [he]
  rw [he,flip_anti,h.identify]

lemma involutive (a : Pair E) : Function.Involutive (h.reflect a) := by
  intro x
  obtain ⟨b,rfl⟩ := h.onto x
  rw [h.reflect_apply,h.reflect_apply,flip_flip]

def motion (a : Pair E) : X ≃ᵢ X where
  toFun := h.reflect a
  invFun := h.reflect a
  left_inv := h.involutive a
  right_inv := h.involutive a
  isometry_toFun := by
    apply Isometry.of_dist_eq
    intro x y
    obtain ⟨b,rfl⟩ := h.onto x
    obtain ⟨c,rfl⟩ := h.onto y
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [h.reflect_apply,h.reflect_apply,h.formula,h.formula,← flip_anti,flip_cost,flip_cost]

lemma motion_p (a b : Pair E) : h.motion a (p b) = p (flip a b) := h.reflect_apply a b

lemma motion_center (x : X) : h.motion (Frames.rep h x) x = x :=
  (congrArg (h.motion (Frames.rep h x)) (Frames.represents h x).symm).trans
    (by rw [h.motion_p,flip_self,Frames.represents h x])
end Projection
end
end PolarHeat.Round
