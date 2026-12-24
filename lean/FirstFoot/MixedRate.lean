/-
A fixed linear combination of the two time slices has derivative with constant term equal to the slope derivative.
-/
import FirstFoot.MixedSwitch

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Mixed

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {t : ℝ}

def atTime (A : Series) (t : ℝ) := A.f (log t)
def rate (A : Series) (t : ℝ) := t⁻¹ • A.d (log t)
def ratio (A B : Series) (t : ℝ) := atTime B t 0 / atTime A t 0
def offset (a g : ℝ) (P B : Coeff) := a⁻¹ • (B - g • P)
def change (A B : Series) (t : ℝ) :=
  offset (atTime A t 0) (ratio A B t) (rate A t) (rate B t)

theorem offset_rapid {P B : Coeff} (hp : Rapid P) (hb : Rapid B) (a g : ℝ) :
    Rapid (offset a g P B) :=
  rapid_smul (rapid_sub hb (rapid_smul hp _)) _

theorem offset_value {P B : Coeff} (hp : Rapid P) (hb : Rapid B) (c x a g : ℝ) :
    Wronskians.value c (offset a g P B) x =
      a⁻¹ * (Wronskians.value c B x - g * Wronskians.value c P x) := by
  rw [offset,value_scale,Wronskians.value,series_sub hb (rapid_smul hp _),Complex.sub_re,
    series_scale,Complex.re_ofReal_mul]
  rfl

theorem rate_rapid (A : Series) (t : ℝ) : Rapid (rate A t) :=
  rapid_smul (A.bound_d.rapid _) _

theorem rate_entry (A : Series) (ht : 0 < t) (j : ℤ) :
    HasDerivAt (fun u => atTime A u j) (rate A t j) t := by
  apply ((A.deriv j _).comp t (Real.hasDerivAt_log ht.ne')).congr_deriv
  exact mul_comm _ _

theorem rate_value (A : Series) (ht : 0 < t) (c x : ℝ) :
    HasDerivAt (fun u => Wronskians.value c (atTime A u) x)
      (Wronskians.value c (rate A t) x) t := by
  apply ((series_deriv A c x _).comp t (Real.hasDerivAt_log ht.ne')).congr_deriv
  rw [rate,value_scale,mul_comm]

theorem change_rapid (A B : Series) (t : ℝ) : Rapid (change A B t) :=
  offset_rapid (rate_rapid A t) (rate_rapid B t) _ _

theorem ratio_deriv (A B : Series) (ht : 0 < t) (ha : atTime A t 0 ≠ 0) :
    HasDerivAt (ratio A B) (change A B t 0) t := by
  apply ((rate_entry B ht 0).fun_div (rate_entry A ht 0) ha).congr_deriv
  simp only [change,offset,ratio,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
  field_simp

theorem change_value (A B : Series) (ht : 0 < t) (c x : ℝ) :
    HasDerivAt (fun u => (atTime A t 0)⁻¹ * (Wronskians.value c (atTime B u) x -
      ratio A B t * Wronskians.value c (atTime A u) x))
      (Wronskians.value c (change A B t) x) t := by
  rw [change,offset_value (rate_rapid A t) (rate_rapid B t)]
  exact ((rate_value B ht c x).fun_sub ((rate_value A ht c x).const_mul _)).const_mul _

end Mixed

end
end HeatKernel.FirstFoot
