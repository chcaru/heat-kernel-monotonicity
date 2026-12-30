/-
Constant-speed smooth motion from one sphere point to the other.
-/
import PolarHeat.SphereDirection
import PolarHeat.RoundManifold

open Filter Real Module Submodule
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Round
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {x y : UnitVec E} {a b : Pair E} {r : ℝ}

variable {X : Type} [MetricSpace X] {p : Pair E → X}

open Bundle Manifold
open scoped Manifold
namespace Frames
variable (s : Frames E F)

open Geometry Riemann

def velocity (x : UnitVec E) (u : UnitVec F) (b t : ℝ) :=
  (-sin (t*b) * b) • x.val + (cos (t*b) * b) • s.up x u.val

lemma velocity_norm (x : UnitVec E) (u : UnitVec F) (b t : ℝ) :
    ‖s.velocity x u b t‖^2 = b^2 := by
  rw [velocity,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,s.perp]
  simp only [norm_smul,Real.norm_eq_abs,LinearIsometry.norm_map,
    x.property,u.property,mul_one,sq_abs,mul_pow,neg_sq]
  linear_combination b^2 * sin_sq_add_cos_sq (t*b)

lemma circle_deriv (x : UnitVec E) (u : UnitVec F) (b t : ℝ) :
    HasDerivAt (fun z : ℝ => (s.circle x u (z*b)).val) (s.velocity x u b t) t := by
  have hd := (hasDerivAt_id' t).mul_const b
  simpa [circle,velocity] using! (hd.cos.smul_const x.val).add (hd.sin.smul_const (s.up x u.val))

include s in
lemma across (x y : UnitVec E) [Nonempty (UnitVec F)] :
    ∃ c : ℝ → UnitVec E, c 0 = x ∧ c 1 = y ∧ ContDiff ℝ ∞ (fun t => (c t).val) ∧
      ∀ t, ∃ v, HasDerivAt (fun z => (c z).val) v t ∧ ‖v‖^2 = angle x y ^ 2 := by
  obtain ⟨u,hu⟩ := s.circle_to x y
  exact ⟨fun t => s.circle x u (t*angle x y),by simp [s.circle_zero],by simpa,
    s.circle_smooth _ _ _,fun t => ⟨_,s.circle_deriv _ _ _ t,s.velocity_norm _ _ _ t⟩⟩
end Frames
end
end PolarHeat.Round
