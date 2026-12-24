/-
The coefficient Wronskian becomes the bracket of the two entire functions.
-/
import FirstFoot.SampleOpposite

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Sampling

open IntegerLaw Laurent Contour RayCount

variable {X Y Z P B : ℤ → ℝ} {b c : ℝ}

theorem wr_value (hp : Rapid P) (hb : Rapid B) (c : ℝ) (z : ℂ) :
    series c (wronskian P B) z =
      series c P z * series c P z + series c P z * series c (D B) z -
        series c (D P) z * series c B z := by
  rw [wronskian,series_sub (rapid_add (rapid_conv hp hp) (rapid_conv hp (rapid_D hb)))
    (rapid_conv (rapid_D hp) hb),series_add (rapid_conv hp hp) (rapid_conv hp (rapid_D hb)),
    series_mul hp hp,series_mul hp (rapid_D hb),series_mul (rapid_D hp) hb]

theorem bracket_value (hx : Tails X) (hb : Rapid (twist B)) (c : ℝ) (z : ℂ) :
    series c (twist (wronskian (Laurent.base (hx.law c)) B)) z =
      ((((hx.law c).mass 0)⁻¹:ℝ):ℂ) *
        (((((hx.law c).mass 0)⁻¹:ℝ):ℂ) * canon hx c z ^ 2 -
          canon hx c z * deriv (field c B) z + deriv (canon hx c) z * field c B z) := by
  have hp := law_rapid hx c
  have hh : deriv (canon hx c) z = series c (D (hx.law c).mass) z :=
    (differentiated hp (rapid_D hp) c z).deriv
  have he : deriv (field c B) z = -series c (D (twist B)) z :=
    (differentiated hb (rapid_D hb) c z).neg.deriv
  rw [twisted_wr,Laurent.base,twist_scalar,twist_twice,wr_value (rapid_smul hp _) hb,
    D_scale,series_scale,series_scale,hh,he,canon,field]
  ring

theorem coefficient_bracket (hx : Tails X) (hy : Tails Y) (hz : Tails Z)
    (hb : Rapid (twist B))
    (hw : wronskian (Laurent.base (hx.law c)) B = b • conv (hy.law c).mass (hz.law c).mass) :
    Bracket (canon hx c) (field c B) (opposite hy hz c (b*(hx.law c).mass 0))
      (((((hx.law c).mass 0)⁻¹:ℝ):ℂ)) := by
  intro z
  have he := bracket_value hx hb c z
  rw [hw,opposite_series] at he
  have hp : (hx.law c).mass 0 ≠ 0 := (hx.active c).mass_zero.ne'
  have hn : (((hx.law c).mass 0:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp
  rw [Complex.ofReal_inv,← div_eq_inv_mul] at he
  rw [Complex.ofReal_inv,← (eq_div_iff hn).mp he]
  rw [opposite,opposite,Complex.ofReal_mul]
  ring

end Sampling

end
end HeatKernel.FirstFoot
