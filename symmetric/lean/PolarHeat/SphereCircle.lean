/-
Parametrized spherical great circles and the exact arc distance along short subarcs.
-/
import PolarHeat.SphereArcSpeed
import PolarHeat.SphereFrames

open Filter Real Module Submodule
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Round
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {x y : UnitVec E} {a b : Pair E} {r : ℝ}

namespace Frames
variable (s : Frames E F)

def circle (x : UnitVec E) (u : UnitVec F) (z : ℝ) : UnitVec E :=
  ⟨cos z • x.val + sin z • s.up x u.val,by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,s.perp]
    simp [norm_smul,x.property,u.property,sq_abs,cos_sq_add_sin_sq]⟩

lemma circle_zero (x : UnitVec E) (u : UnitVec F) : s.circle x u 0 = x := by
  apply Subtype.ext
  simp [circle]

lemma circle_dot (x : UnitVec E) (u : UnitVec F) (z w : ℝ) :
    ⟪(s.circle x u z).val,(s.circle x u w).val⟫ = cos (z-w) := by
  simp only [circle,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,LinearIsometry.norm_map,x.property,u.property,s.perp,
    real_inner_comm x.val (s.up x u.val),cos_sub]
  ring

lemma arc_circle (x : UnitVec E) (u : UnitVec F) {z w : ℝ} (h : |z-w| ≤ π) (r : ℝ) :
    arc r (s.circle x u z) (s.circle x u w) = r * |z-w| := by
  rw [arc,s.circle_dot,← cos_abs,arccos_cos (abs_nonneg _) h]

lemma circle_smooth (x : UnitVec E) (u : UnitVec F) (b : ℝ) :
    ContDiff ℝ ∞ (fun t : ℝ => (s.circle x u (t*b)).val) := by
  simp only [circle]
  fun_prop
end Frames
end
end PolarHeat.Round
