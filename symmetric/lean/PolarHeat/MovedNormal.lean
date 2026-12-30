/-
Equivariance of the smooth quotient, even at intersections and for either choice of normal.
-/
import PolarHeat.NormalDivision

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Geometry Module MeasureTheory
open scoped ContDiff
variable {a v : V} {s u : ℝ} {f : V → ℝ} {F H : ℝ × V → ℝ}

lemma normal_slice (h : ContDiff ℝ ∞ F) (a x : V) (s : ℝ) :
    normalQuot F a (s,x) =
      chord 0 (fun z => second (slice F s) z a a) (bounce a x) x / ‖a‖^2 := by
  unfold normalQuot
  congr 1
  apply intervalIntegral.integral_congr
  intro r _
  simp only [Prod.mk_sub_mk,sub_self,Prod.smul_mk,smul_zero,Prod.mk_add_mk,add_zero,slice_hess h]

lemma normal_neg (h : ContDiff ℝ ∞ F) (a x : V) (s : ℝ) :
    normalQuot F (-a) (s,x) = normalQuot F a (s,x) := by
  rw [normal_slice h,normal_slice h,bounce_neg,norm_neg]
  simp only [second,map_neg,neg_apply,neg_neg]

lemma normal_move (h : ContDiff ℝ ∞ F) (A : V ≃ₗᵢ[ℝ] V)
    (he : ∀ z, F (s,A z) = F (s,z)) (a x : V) :
    normalQuot F (A a) (s,A x) = normalQuot F a (s,x) := by
  rw [normal_slice h,normal_slice h,← bounce_move,A.norm_map]
  congr 1
  apply intervalIntegral.integral_congr
  intro r _
  have hh := pull_hessian A ((slice_smooth h s).of_le (by decide))
    (bounce a x + r • (x-bounce a x)) a a
  rw [show slice F s ∘ A = slice F s from funext he] at hh
  simp only [← map_sub,← map_smul,← map_add]
  exact congrArg (r^0 • ·) hh.symm

lemma chord_move (A : V ≃ₗᵢ[ℝ] V) (he : ∀ z, f (A z) = f z) (n : ℕ) (x y : V) :
    chord n f (A x) (A y) = chord n f x y := by
  apply intervalIntegral.integral_congr
  intro r _
  simp only [← map_sub,← map_smul,← map_add,he]
end
end PolarHeat.Stratum
