/-
A nonnegative function with second derivative at most C is bounded
above by a nonnegative quadratic at each base point. Its discriminant
controls the first derivative. Apply this to each translated line.
-/
import CommonRay.Hessian
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Algebra.QuadraticDiscriminant

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Geometric

variable {n : ℕ}

theorem slope_sq {f v w : ℝ → ℝ} {C : ℝ} (hf : ∀ s, 0 ≤ f s) (hw : ∀ s, w s ≤ C)
    (hd : ∀ s, HasDerivAt f (v s) s) (he : ∀ s, HasDerivAt v (w s) s) :
    v 0 ^ 2 ≤ 2*C*f 0 := by
  let F := fun x => f x - C/2 * x^2
  let D := fun x => v x - C*x
  have hF (x : ℝ) : HasDerivAt F (D x) x := by
    apply (hd x).sub (g := fun s => C/2 * s^2)
    exact (((hasDerivAt_id' x).pow 2).const_mul (C/2)).congr_deriv (by norm_num; ring)
  have hD (x : ℝ) : HasDerivAt D (w x - C) x := by
    simpa only [mul_one] using! (he x).fun_sub ((hasDerivAt_id' x).const_mul C)
  have hdF : deriv F = D := funext fun s => (hF s).deriv
  have hc : ConcaveOn ℝ Set.univ F := by
    apply concaveOn_univ_of_deriv2_nonpos (fun x => (hF x).differentiableAt)
    · rw [hdF]
      exact fun x => (hD x).differentiableAt
    intro x
    change deriv (deriv F) x ≤ 0
    rw [hdF,(hD x).deriv]
    exact sub_nonpos.mpr (hw x)
  have hq (x : ℝ) : 0 ≤ C/2 * (x*x) + v 0 * x + f 0 := by
    rcases lt_trichotomy x 0 with h|rfl|h
    · have hs := hc.le_slope_of_hasDerivAt (Set.mem_univ _) (Set.mem_univ _) h (hF 0)
      rw [slope_def_field,le_div_iff₀ (sub_pos.mpr h)] at hs
      dsimp only [F,D] at hs
      nlinarith [hf x]
    · simpa using hf 0
    have hs := hc.slope_le_of_hasDerivAt (Set.mem_univ _) (Set.mem_univ _) h (hF 0)
    rw [slope_def_field,div_le_iff₀ (sub_pos.mpr h)] at hs
    dsimp only [F,D] at hs
    nlinarith [hf x]
  have hh := discrim_le_zero hq
  unfold discrim at hh
  linarith

theorem gradient (hn : 0 < n) {t : ℝ} (ht : 0 < t) {X : Mat n} (hX : Tangent X)
    (g : SU n) : velocity hn X t g ^ 2 ≤
      4 * cost X * (density (t/2) (1:SU n) / t) * density t g := by
  have hs := slope_sq (fun r => (density_pos hn ht (g * ray X hX.path r)).le)
    (fun r => hessian hn ht hX (g * ray X hX.path r)) (first hn ht hX g) (second hn ht hX g)
  rw [ray_start,mul_one] at hs
  exact hs.trans_eq (by ring)

end
end HeatKernel.FirstFoot.CommonRay
