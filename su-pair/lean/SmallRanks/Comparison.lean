/-
At a positive maximum the equation forces a nonnegative row action.
No estimate on second derivatives of the logarithmic slope enters.
-/
import SmallRanks.Curvature
import SmallRanks.Evolution

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.SmallRanks
noncomputable section

open Turns Weyl MatrixHeat

variable {t x y a b : ℝ} {F w z : Scalar} {A : ℝ → ℝ → ℝ}

/-- A maximum up to the current time, local in each spatial variable. -/
structure Maximum (F : Scalar) (t x y : ℝ) : Prop where
  past : ∀ s ∈ Set.Icc 0 t, F s x y ≤ F t x y
  horiz : IsLocalMax (fun r => F t r y) x
  vert : IsLocalMax (F t x) y

structure Slope (A : ℝ → ℝ → ℝ) (x y a b : ℝ) : Prop where
  xreg : ContDiffAt ℝ 2 (fun r => A r y) x
  yreg : ContDiffAt ℝ 2 (A x) y
  first : HasDerivAt (fun r => A r y) a x
  second : HasDerivAt (A x) b y

theorem compare (ht : 0 < t) (hm : Maximum F t x y)
    (ha : Slope A x y a b) (hw : Flat w) (hz : Flat z) (h0 : w t x y = 0)
    (he : ∀ᶠ r in 𝓝 x, ∀ᶠ s in 𝓝 y, ∀ u, F u r s = z u r s - A r s * w u r s) :
    0 ≤ a * dx w t x y + b / 3 * dy w t x y := by
  have hx := subtract_product hm.horiz
    (show (fun r => F t r y) =ᶠ[𝓝 x] fun r => z t r y - A r y * w t r y by
      filter_upwards [he] with r hr using hr.self_of_nhds t)
    (hz.x t y).contDiffAt ha.xreg (hw.x t y).contDiffAt h0 ha.first
  have hy := subtract_product hm.vert
    (show F t x =ᶠ[𝓝 y] fun s => z t x s - A x s * w t x s by
      filter_upwards [he.self_of_nhds] with s hs using hs t)
    (hz.y t x).contDiffAt ha.yreg (hw.y t x).contDiffAt h0 ha.second
  have hd : HasDerivAt (fun u => F u x y)
      (diffusion z t x y - A x y * diffusion w t x y) t := by
    simp only [he.self_of_nhds.self_of_nhds]
    exact (hz.heat t x y).fun_sub ((hw.heat t x y).const_mul _)
  have hl := time_min hd.neg ht (fun s hs => neg_le_neg (hm.past s hs))
  unfold diffusion at hl
  change deriv (deriv (fun r => z t r y)) x - A x y * deriv (deriv (fun r => w t r y)) x ≤ _ at hx
  change dx (dx z) t x y - A x y * dx (dx w) t x y ≤ 2*a*dx w t x y at hx
  change dy (dy z) t x y - A x y * dy (dy w) t x y ≤ 2*b*dy w t x y at hy
  linarith

end
end HeatKernel.FirstFoot.SmallRanks
