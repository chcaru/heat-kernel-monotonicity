/-
A scalar equation for the slope derivative, the two variations and the logarithmic derivatives of H.
-/
import FirstFoot.MixedBilinear

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Mixed

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

open Jets
variable {m : ℕ} {t y c : ℝ}

def U (m : ℕ) (t x : ℝ) := 1 - ((lower m).wr.P t x).b / (lower m).eval t x
def V (m : ℕ) (t x : ℝ) := ((lower m).wr.K t x).a / (lower m).eval t x

theorem lower_second (ht : 0 < t) {x : ℝ} (hq : (lower m).eval t x ≠ 0) :
    ((lower m).wr.P t x).c =
      ((1-U m t x)^2 - deriv (U m t) x)*(lower m).eval t x := by
  have hd := ((((lower m).wr.horizontal t ht).b x).fun_div
    ((lower m).derivative ht x) hq).const_sub 1
  change HasDerivAt (U m t) _ x at hd
  rw [hd.deriv,U,Heat.slope]
  field_simp
  ring

theorem equation (hm : 0 < m) (ht : 0 < t) (hn : (A m ht c).f y 0 ≠ 0)
    {x : ℝ} (hq : (lower m).eval t x ≠ 0) :
    combine y (Wronskians.value c (delta m t c y) x)
      (Wronskians.value c (P m ht c y) x) (Wronskians.value c (D (P m ht c y)) x)
      (Wronskians.value c (B m ht c y) x) (Wronskians.value c (D (B m ht c y)) x)
      (Wronskians.value c (D (D (B m ht c y))) x)
      (U m t x) (deriv (U m t) x) (V m t x) = 0 := by
  apply reduce (mul_ne_zero hn (exp_pos ((y+1)*x)).ne') hq
  have he := subtract_eq hm ht y x (x+g m t c y)
  have hb : ((lower m).wr.P t x).b = (1-U m t x)*(lower m).eval t x := by
    rw [U,sub_sub_cancel,div_mul_cancel₀ _ hq]
  have hk : ((lower m).wr.K t x).a = V m t x*(lower m).eval t x :=
    (div_mul_cancel₀ _ hq).symm
  rw [eval_delta ht hn,eval_B ht hn,second_B ht hn,first_B ht hn,first_A ht hn,eval_P ht hn,
    hb,hk,lower_second ht hq] at he
  exact he

end Mixed

end
end HeatKernel.FirstFoot
