/-
The product exponential and its scaled first variations before projection.
-/
import PolarHeat.SphereJacobi
import PolarHeat.RoundRealization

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

def great (r ρ : ℝ) (a : Pair E) (w : Two F) : Pair E :=
  (s.sphereExp a.1 (r⁻¹ • w.fst),s.sphereExp a.2 (ρ⁻¹ • w.snd))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
lemma great_zero (r ρ : ℝ) (a : Pair E) : s.great r ρ a 0 = a := by simp [great,s.sphere_zero]

omit [FiniteDimensional ℝ F] in
theorem great_smooth (a : Pair E) : letI := s.atlasFor h
    ContMDiff 𝓘(ℝ,Two F) 𝓘(ℝ,Two F) ∞ (p ∘ s.great r ρ a) := by
  letI := s.atlasFor h
  intro z
  exact s.lifted h
    ((s.endpoint_smooth a.1).comp (contDiff_const.smul (split F).contDiff.fst)).contDiffAt
    ((s.endpoint_smooth a.2).comp (contDiff_const.smul (split F).contDiff.snd)).contDiffAt

def distortion (r : ℝ) (x : UnitVec E) (v w : F) :=
  ‖fderiv ℝ (s.endpoint x) (r⁻¹ • v) w‖^2

omit [FiniteDimensional ℝ F] in
lemma lift_derivative (hr : 0 < r) (x : UnitVec E) (v w : F) :
    ∃ u, HasDerivAt (fun t : ℝ => (s.sphereExp x (r⁻¹ • (v+t • w))).val) u 0 ∧
      r^2 * ‖u‖^2 = s.distortion r x v w := by
  have hd := (s.endpoint_smooth x).differentiable (by simp) (r⁻¹ • v)
  have hl : HasDerivAt (fun t : ℝ => r⁻¹ • (v+t • w)) (r⁻¹ • w) 0 := by
    simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add v).const_smul r⁻¹
  refine ⟨_,hd.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hl (by simp),?_⟩
  rw [map_smul,norm_smul,norm_inv,mul_pow,Real.norm_eq_abs,abs_of_pos hr,distortion]
  field_simp
end Frames
end
end PolarHeat.Round
