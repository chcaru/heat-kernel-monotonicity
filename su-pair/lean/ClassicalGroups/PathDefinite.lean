/-
The three scalar matrices have definite normal Hessian throughout the interpolation.
-/
import ClassicalGroups.TriangleRanks

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Triangle
noncomputable section

open Turns Wronskians Weyl SmallRanks Geometric
open Transitions (space space_smooth space_ray second second_line scalar_hessian)
open HeatKernel.ClassicalGroups.Matching

variable {t x y s : ℝ} {P Q : SU 3} {X Y Z : Mat 3}
open scoped MatrixHeat


theorem square_trace_negative (hx : Tangent X) (hn : X ≠ 0) :
    (X * X).trace.re < 0 := by
  have hp : 0 < pairing X X := by
    rw [MetricHeat.pairing_self hx]
    exact (speedSq_nonneg X).lt_of_ne fun h => hn (MetricHeat.speed_zero h.symm)
  simpa [pairing] using hp

theorem min_trace_positive (hp : minimumSet P) (hx : Tangent X) (hn : X ≠ 0) :
    0 < (P.val * X * X).trace.re := by
  obtain ⟨z,hz⟩ : ∃ z : ℂ, P.val = z • (1:Mat 3) := by
    rcases hp with rfl|rfl <;> exact ⟨_,Transitions.scalar_eq _ _⟩
  have hr := re_min hp
  change P.val.trace.re = _ at hr
  rw [hz,Matrix.trace_smul,Matrix.trace_one] at hr
  norm_num at hr
  have he : (X * X).trace.im = 0 := by
    apply Complex.conj_eq_iff_im.mp
    change star (X*X).trace = _
    rw [← Matrix.trace_conjTranspose,← Matrix.star_eq_conjTranspose,star_mul,hx.1,neg_mul_neg]
  rw [hz,smul_mul_assoc,one_mul,smul_mul_assoc,Matrix.trace_smul,smul_eq_mul,
    Complex.mul_re,he,mul_zero,sub_zero]
  exact mul_pos_of_neg_of_neg (by linarith) (square_trace_negative hx hn)

theorem grad2_pole (ht : 0 < t) (hs : s ∈ Scene.segment) (X : alg) (hn : X.val ≠ 0) :
    grad2 (W t s) 1 X X < 0 := by
  have hp : stationary t (1:SU 3) := at_involution ht (one_mul _)
  rw [grad2_at ht hp,show (1:SU 3).val = 1 from rfl,one_mul]
  simpa only [mul_zero,add_zero] using convex_lt hs
    (square_trace_negative X.property hn) (pole_negative ht X.property hn)

theorem grad2_min (ht : 0 < t) (hs : s ∈ Scene.segment) (hp : minimumSet P)
    (X : alg) (hn : X.val ≠ 0) : 0 < grad2 (W t s) P X X := by
  rw [grad2_at ht ((loci ht P).mpr (.inr hp))]
  simpa only [mul_zero,add_zero] using convex_lt hs
    (min_trace_positive hp X.property hn) (center_positive ht hp X.property hn)
end
end HeatKernel.FirstFoot.Triangle
