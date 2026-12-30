/-
Smooth hemisphere parametrization with the chosen tangent isometry as differential.
-/
import PolarHeat.SphereGraph
import Mathlib.Analysis.SpecialFunctions.Sqrt

open Filter Real Module Submodule
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Round
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {x y : UnitVec E} {a b : Pair E} {r : ℝ}

namespace Frames
variable (s : Frames E F)

def vector (x : UnitVec E) (v : F) := (s.graph x v).val

lemma smooth (x : UnitVec E) : ContDiff ℝ ∞ (s.vector x) := by
  have hh : ContDiff ℝ ∞ (s.head x) := contDiff_const.add (s.up x).contDiff
  exact ((hh.norm ℝ (s.head_ne x)).inv (fun v => norm_ne_zero_iff.mpr (s.head_ne x v))).smul hh

lemma plane_smooth {z : E} (h : ⟪x.val,z⟫ ≠ 0) : ContDiffAt ℝ ∞ (s.plane x) z :=
  ((contDiffAt_const.inner ℝ contDiffAt_id).inv h).smul (s.down x).contDiff.contDiffAt

lemma vector_zero (x : UnitVec E) : s.vector x 0 = x.val := by rw [vector,s.graph_zero]

lemma vector_derivative (x : UnitVec E) (v : F) :
    fderiv ℝ (s.vector x) 0 v = s.up x v := by
  have hl := (hasDerivAt_id' (0:ℝ)).smul_const v
  have hd := ((s.smooth x).differentiable (by simp) 0).hasFDerivAt.comp_hasDerivAt_of_eq
    (0:ℝ) hl (by simp)
  have hh : HasDerivAt (fun t : ℝ => s.head x (t • v)) (s.up x v) 0 := by
    simpa [head] using ((hasDerivAt_id' (0:ℝ)).smul_const (s.up x v)).const_add x.val
  have hz : s.head x 0 = x.val := by simp [head]
  have hn := hh.norm_sq.sqrt (by simp [hz,x.property])
  have hi : HasDerivAt (fun t : ℝ => ‖s.head x (t • v)‖) 0 0 := by
    simpa [Real.sqrt_sq (norm_nonneg _),hz,s.perp] using hn
  have ha := (hi.inv (by simp [hz,x.property])).smul hh
  simpa [hz,x.property] using hd.unique ha
end Frames
end
end PolarHeat.Round
