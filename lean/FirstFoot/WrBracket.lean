/-
The derivative of the exponential supplies exactly the extra square in the bracket.
-/
import FirstFoot.WrTurn

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Wronskians

open Jets IntegerLaw Laurent Contour RayCount Sampling

variable {m : ℕ} {P B : ℤ → ℝ} {t s c a r : ℝ}

theorem rapid_gradient (A : Deformation P) : Rapid A.B := by
  simpa only [twist_twice] using rapid_twist (rapid A)

theorem bracket (f : Heat (m+2)) (ht : 0 < t) (hp : Rapid P) (hb : Rapid B)
    (he : ∀ x, f.trim.eval t x = a*exp ((s+1)*x)*value c P x)
    (hf : ∀ x, f.tangent.eval t x =
      exp ((s+1)*x)*((r+a*x)*value c P x + a*value c B x)) (x : ℝ) :
    a^2 * exp ((s+1)*x)^2 * value c (wronskian P B) x =
      f.trim.trim.eval t x * f.eval t x := by
  have h := ((hasDerivAt_id' x).const_mul (s+1)).exp
  have hd := Spatial.same (f.trim.derivative ht x)
    ((h.const_mul a).fun_mul (value_deriv hp c x)) he
  have hk := Spatial.same (f.tangent.derivative ht x)
    (h.fun_mul (((((hasDerivAt_id' x).const_mul a).const_add r).fun_mul
      (value_deriv hp c x)).fun_add ((value_deriv hb c x).const_mul a))) hf
  rw [← f.minor_identity,hd,hk,he,hf,value_wr hp hb]
  ring

theorem balanced_identity {d e : ℝ} (hde : d+e=2*(s+1)) {f : Heat (m+2)} {A : Deformation P}
    (ht : 0 < t) (hturn : Turn f t s c A) (hp : Rapid P)
    {H V : ℤ → ℝ} (hh : Rapid H) (hv : Rapid V)
    {u v : ℝ} (hu : 0 < u) (hw : 0 < v)
    (hH : ∀ x, f.trim.trim.eval t x = u*exp (d*x)*value c H x)
    (hV : ∀ x, f.eval t x = v*exp (e*x)*value c V x) :
    ∃ b : ℝ, 0 < b ∧ wronskian P A.B = b • conv H V := by
  obtain ⟨l,q,hl,he,hf⟩ := hturn.expand hp
  have hb := rapid_gradient A
  refine ⟨u*v/l^2,by positivity,determine (c := c) (rapid_wr hp hb)
    (rapid_smul (rapid_conv hh hv) _) fun x => ?_⟩
  apply mul_left_cancel₀ (show l^2 * exp ((s+1)*x)^2 ≠ 0 by positivity)
  have hz : exp (d*x) * exp (e*x) = exp ((s+1)*x)^2 := by
    rw [pow_two,← exp_add,← exp_add]
    congr 1
    rw [← add_mul,hde]
    ring
  rw [bracket f ht hp hb he hf,hH,hV,value_product hh hv,← hz]
  field_simp

theorem coefficient_identity {f : Heat (m+2)} {A : Deformation P}
    (ht : 0 < t) (hturn : Turn f t s c A) (hp : Rapid P)
    {H V : ℤ → ℝ} (hh : Rapid H) (hv : Rapid V)
    {u v : ℝ} (hu : 0 < u) (hw : 0 < v)
    (hH : ∀ x, f.trim.trim.eval t x = u*exp x*value c H x)
    (hV : ∀ x, f.eval t x = v*exp ((2*s+1)*x)*value c V x) :
    ∃ b : ℝ, 0 < b ∧ wronskian P A.B = b • conv H V :=
  balanced_identity (d := 1) (e := 2*s+1) (by ring) ht hturn hp hh hv hu hw
    (by simpa only [one_mul] using hH) hV

end Wronskians

end
end HeatKernel.FirstFoot
