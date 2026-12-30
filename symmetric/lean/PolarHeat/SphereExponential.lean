/-
Use the rotation flow to prove smoothness of the explicit exponential, including the zero vector.
-/
import PolarHeat.SphereGenerator
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

open Filter Real Module Submodule
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Round
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {x y : UnitVec E} {a b : Pair E} {r : ℝ}

namespace Frames
variable (s : Frames E F)

open MatrixFlow

def endpoint (x : UnitVec E) (v : F) := cos ‖v‖ • x.val + sinc ‖v‖ • s.up x v

lemma endpoint_line (x : UnitVec E) (u : UnitVec F) (t : ℝ) :
    s.endpoint x (t • u.val) = (s.circle x u t).val := by
  have he : sinc |t| = sinc t := by rcases abs_choice t with h|h <;> simp [h]
  have hm : sinc t * t = sin t := by
    by_cases h : t = 0
    · simp [h]
    rw [sinc_of_ne_zero h,div_mul_cancel₀ _ h]
  simp only [endpoint,norm_smul,Real.norm_eq_abs,u.property,mul_one,cos_abs,he,map_smul,
    smul_smul,hm,circle]

variable [Nonempty (UnitVec F)]

def sphereExp (x : UnitVec E) (v : F) : UnitVec E :=
  ⟨s.endpoint x v,by
    obtain ⟨u,hu⟩ := direction v
    rw [← hu,s.endpoint_line]
    exact (s.circle x u _).property⟩

lemma sphere_line (x : UnitVec E) (u : UnitVec F) (t : ℝ) :
    s.sphereExp x (t • u.val) = s.circle x u t :=
  Subtype.ext (s.endpoint_line _ _ _)

lemma sphere_zero (x : UnitVec E) : s.sphereExp x 0 = x := by
  apply Subtype.ext
  simp [sphereExp,endpoint]

variable [FiniteDimensional ℝ E]

omit [Nonempty (UnitVec F)] in
lemma evolution (x : UnitVec E) (u : UnitVec F) (a t : ℝ) :
    flow (s.generator x (a • u.val)) t x.val = (s.circle x u (t*a)).val := by
  have hd (z) : HasDerivAt (fun y : ℝ => (s.circle x u (y*a)).val)
      (s.generator x (a • u.val) (s.circle x u (z*a)).val) z := by
    convert s.circle_deriv x u a z using 1
    simp only [s.generator_apply,circle,velocity,map_smul,inner_add_right,real_inner_smul_left,
      real_inner_smul_right,real_inner_self_eq_norm_sq,x.property,u.property,
      LinearIsometry.norm_map,s.perp,real_inner_comm x.val (s.up x u.val)]
    module
  simpa [s.circle_zero] using evolve hd t

theorem endpoint_smooth (x : UnitVec E) : ContDiff ℝ ∞ (s.endpoint x) := by
  have he : s.endpoint x = fun v => NormedSpace.exp (s.generator x v) x.val := by
    funext v
    obtain ⟨u,hu⟩ := direction v
    rw [← hu,s.endpoint_line]
    simpa using (s.evolution x u ‖v‖ 1).symm
  rw [he]
  exact (MatrixFlow.smooth.comp (s.generator_smooth x)).clm_apply contDiff_const
end Frames
end
end PolarHeat.Round
