/-
First and second physical directional derivatives, including zeros of individual factors.
-/
import PolarHeat.ZonalShift

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Harmonic

open scoped ContDiff
namespace Spheres
variable {J : Fin (n+1) → ℕ}

lemma affine_slope {F : ℝ → ℝ} {a b c : ℝ} (h : HasDerivAt F b a) :
    HasDerivAt (fun u : ℝ => F (a+u*π) * c) (b * π * c) 0 := by
  have ha := ((hasDerivAt_id' (0:ℝ)).mul_const π).const_add a
  rw [one_mul] at ha
  exact (HasDerivAt.comp 0 (by simpa only [zero_mul,add_zero] using h :
    HasDerivAt F b ((fun u : ℝ => a+u*π) 0)) ha).mul_const c

theorem slope (h : Chart r f) (s : ℝ) (J : Fin (n+1) → ℕ) (x : V) (i) :
    fderiv ℝ (tensor r s f J) x (f i) =
      deriv (zonal s (J i)) (π * entry r f x i) * π * rest r s f J i x := by
  apply (fixed_line ((tensor_smooth r s f J).differentiable (by simp) x) (f i)).unique
  simp_rw [factor r s f J _ i,shift h,rest_shift h]
  exact affine_slope (diff _ _ _)

theorem second_slope (h : Chart r f) (s : ℝ) (J : Fin (n+1) → ℕ) (x : V) (i) :
    second (tensor r s f J) x (f i) (f i) =
      deriv (deriv (zonal s (J i))) (π * entry r f x i) * π^2 * rest r s f J i x := by
  have hf : ContDiff ℝ 2 (tensor r s f J) := contDiff_infty.mp (tensor_smooth r s f J) 2
  apply (fixed_second hf x (f i) (f i)).unique
  have h₂ : ContDiff ℝ (1+1) (zonal s (J i)) := contDiff_infty.mp (smooth s (J i)) 2
  simp_rw [slope h,shift h,rest_shift h, mul_assoc]
  rw [sq,mul_assoc,← mul_assoc _ Real.pi (π * rest r s f J i x)]
  exact affine_slope (h₂.deriv'.differentiable one_ne_zero _).hasDerivAt

end Spheres
end
end PolarHeat.ClassicalType
