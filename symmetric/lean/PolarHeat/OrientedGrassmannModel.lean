/-
The standard oriented Grassmannian described by the block exponential. The metric parameter r is the squared angular speed per squared unit length.
-/
import PolarHeat.StiefelWordImage
import PolarHeat.GrassmannGeodesic
import PolarHeat.GrassmannOrientationSystem

open Filter Matrix
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open CartanMatrix MatrixFlow

namespace ThreePlane

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {s : ℕ}

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    (e : T ≃ₗ[ℝ] Tangent s)

variable {X : Type} [MetricSpace X] {r : ℝ} {p : T → X}

def length (r : ℝ) (Z : Tangent s) := Real.sqrt ((∑ p, ∑ i, (Z p i)^2) / r)

structure Describes (r : ℝ) (p : T → X) (e : T ≃ₗ[ℝ] Tangent s) : Prop where
  positive : 0 < r
  onto : Function.Surjective p
  scale : ∀ x, ∑ a, ∑ i, (e x a i)^2 = r * ‖x‖^2
  endpoints : ∀ x y, p x = p y ↔ Same (point (e x)) (point (e y))
  frames : ∀ A : Frame s, Stiefel A → ∃ x, Same (point (e x)) A
  distance : ∀ x y, IsLeast {l : ℝ | ∃ Z : Tangent s,
    Same (frame (motion (e x) * motion Z)) (point (e y)) ∧ l = length r Z} (dist (p x) (p y))

variable {e}

omit [FiniteDimensional ℝ T] in
lemma Describes.len (d : Describes r p e) (x : T) : length r (e x) = ‖x‖ := by
  rw [length,d.scale,mul_div_cancel_left₀ _ d.positive.ne',Real.sqrt_sq (norm_nonneg _)]

end ThreePlane
end
end PolarHeat
