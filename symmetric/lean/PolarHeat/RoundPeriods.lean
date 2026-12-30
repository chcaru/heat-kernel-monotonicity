/-
The great circles close exactly at simultaneous integral or simultaneous odd half turns.
-/
import PolarHeat.RoundJacobiIdentity
import PolarHeat.RoundLattice
import PolarHeat.RoundAngles

open Filter Real Module Submodule
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Round
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {x y : UnitVec E} {a b : Pair E} {r ρ : ℝ}

variable {X : Type} [MetricSpace X] {p : Pair E → X}

open Bundle Manifold
open scoped Manifold
namespace Frames
variable (s : Frames E F)

open Geometry Riemann

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (h : Projection r ρ p)

variable [Nonempty (UnitVec F)]

open RoundRoot
attribute [local instance] JacobiFrame.normed JacobiFrame.inner

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [Nonempty (UnitVec F)] in
lemma circle_inner (x : UnitVec E) (u : UnitVec F) (z : ℝ) :
    ⟪x.val,(s.circle x u z).val⟫ = cos z := by
  have he := s.circle_dot x u 0 z
  simpa [s.circle_zero] using he

omit [FiniteDimensional ℝ E] in
include h in
lemma period_iff (u : UnitVec F) (a : Pair E) (v : Two ℝ) :
    (p ∘ s.great r ρ a) ((jacobi u r ρ).axis v) = (p ∘ s.great r ρ a) 0 ↔
      v ∈ RoundRoot.periods u r ρ := by
  rw [Function.comp_apply,Function.comp_apply,s.great_zero,h.fiber,test u h.pos h.right,full_turns]
  change s.great r ρ a (RoundRoot.plane u v) = a ∨
    s.great r ρ a (RoundRoot.plane u v) = anti a ↔ _
  have he : s.great r ρ a (RoundRoot.plane u v) =
      (s.circle a.1 u (r⁻¹ * v.fst),s.circle a.2 u (ρ⁻¹ * v.snd)) := by
    rw [← s.sphere_line,← s.sphere_line,mul_smul,mul_smul]
    rfl
  rw [he,Prod.ext_iff,Prod.ext_iff]
  simp only [anti,opposite_iff]
  simp only [same_iff,s.circle_inner]
end Frames
end
end PolarHeat.Round
