/-
Express the frame form by the two scaled sinc factors and the radial pair.
-/
import PolarHeat.RoundJacobiFrame

open Filter Real Module Submodule
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Round
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {x y : UnitVec E} {a b : Pair E} {r : ℝ}

variable {X : Type} [MetricSpace X] {p : Pair E → X}

open Frames PDE Deck
namespace RoundRoot

variable (u : UnitVec F)

variable [FiniteDimensional ℝ F] (w : Two F)

omit [FiniteDimensional ℝ F] in
lemma phases (hr : 0 < r) (v : Two ℝ) :
    π * ⟪(roots u r true).a,v⟫ = r⁻¹ * v.fst ∧
    π * ⟪(roots u r false).a,v⟫ = r⁻¹ * v.snd := by
  have hp := pi_pos
  simp [roots,WithLp.prod_inner_apply]
  constructor <;> field_simp

attribute [local instance] JacobiFrame.normed JacobiFrame.inner
lemma model (hr : 0 < r) (v : Two ℝ) :
    (jacobi u r).form v w =
      ⟪u.val,w.fst⟫^2 + sinc (r⁻¹ * v.fst)^2 * ‖transverse u w.fst‖^2 +
      (⟪u.val,w.snd⟫^2 + sinc (r⁻¹ * v.snd)^2 * ‖transverse u w.snd‖^2) := by
  rw [JacobiFrame.form,Fintype.sum_bool,(phases u hr v).1,(phases u hr v).2]
  change ‖(plane u).range.starProjection w‖^2 +
    (sinc _ ^ 2 * ‖(left u).range.starProjection w‖^2 +
     sinc _ ^ 2 * ‖(right u).range.starProjection w‖^2) = _
  rw [radial_norm,proj_left,proj_right,LinearIsometry.norm_map,LinearIsometry.norm_map]
  simp only [Submodule.coe_norm,transversePart]
  ring
end RoundRoot
end
end PolarHeat.Round
