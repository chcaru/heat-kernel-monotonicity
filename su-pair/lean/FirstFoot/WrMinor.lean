/-
The spatial Wronskian of the middle determinant and its turn derivative.
-/
import FirstFoot.WrScores

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Wronskians

open Jets IntegerLaw Laurent Contour RayCount Sampling

variable {m : ℕ} {P B : ℤ → ℝ}

namespace Heat

def tangent (f : Heat (m+2)) := f.select ((0 : Fin (m+1)).succ.succAbove)

def eval (f : Heat m) (t x : ℝ) := (f.wr.P t x).a
def slope (f : Heat m) (t x : ℝ) := (f.wr.P t x).b

theorem derivative (f : Heat m) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (f.eval t) (f.slope t x) x := (f.wr.horizontal t ht).a x

theorem minor_identity (f : Heat (m+2)) (t x : ℝ) :
    f.trim.eval t x * f.tangent.slope t x - f.trim.slope t x * f.tangent.eval t x =
      f.trim.trim.eval t x * f.eval t x := by
  let p := f.p t x
  let u := strip ∘ p
  let v := drop ∘ p
  change minor u (consecutive (m+1)) * step 1 (minor v) (consecutive (m+1)) -
    step 1 (minor u) (consecutive (m+1)) * minor v (consecutive (m+1)) =
      minor (strip ∘ u) (consecutive m) * minor p (consecutive (m+2))
  rw [first_order,first_order,cons_top (m+1),cons_top m,top_pair]
  simp only [minor,top_eq,pair_eq]
  exact jacobi (stack m p) (p m) (p (m+1))

end Heat

theorem rapid_wr (hp : Rapid P) (hb : Rapid B) : Rapid (wronskian P B) :=
  rapid_sub (rapid_add (rapid_conv hp hp) (rapid_conv hp (rapid_D hb)))
    (rapid_conv (rapid_D hp) hb)

theorem value_wr (hp : Rapid P) (hb : Rapid B) (c x : ℝ) :
    value c (wronskian P B) x =
      value c P x ^ 2 + value c P x * value c (D B) x - value c (D P) x * value c B x := by
  apply Complex.ofReal_injective
  rw [value_cast (rapid_wr hp hb),wr_value hp hb]
  push_cast
  rw [value_cast hp,value_cast hb,value_cast (rapid_D hp),value_cast (rapid_D hb),pow_two]

theorem value_product (hp : Rapid P) (hb : Rapid B) (a c x : ℝ) :
    value c (a • conv P B) x = a * value c P x * value c B x := by
  apply Complex.ofReal_injective
  rw [value_cast (rapid_smul (rapid_conv hp hb) _),series_scale,series_mul hp hb]
  push_cast
  rw [value_cast hp,value_cast hb,mul_assoc]

end Wronskians

end
end HeatKernel.FirstFoot
