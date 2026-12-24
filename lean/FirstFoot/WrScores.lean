/-
Uniqueness of the coefficients from values on the positive real axis.
-/
import FirstFoot.WrBilinear

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Wronskians

open Jets IntegerLaw Laurent Contour RayCount Sampling

variable {P B : ℤ → ℝ} {c : ℝ}

def value (c : ℝ) (P : ℤ → ℝ) (x : ℝ) := (series c P x).re

theorem value_cast (hp : Rapid P) (c x : ℝ) : (value c P x : ℂ) = series c P x :=
  Complex.ext rfl (real_edges hp x (.inl (Complex.ofReal_im _))).symm

theorem value_deriv (hp : Rapid P) (c x : ℝ) :
    HasDerivAt (value c P) (value c (D P) x) x :=
  (differentiated hp (rapid_D hp) c x).real_of_complex

theorem summable (hp : Rapid P) : Summable P := by
  exact (hp 0).congr fun i => by simp [stretch]

theorem rapid_sub (hp : Rapid P) (hb : Rapid B) : Rapid (P-B) := by
  intro x
  refine ((hp x).sub (hb x)).congr fun i => ?_
  simp [stretch,mul_sub]

theorem coeff_recovery (hp : Rapid P) (hb : Rapid B)
    (he : ∀ t, Contour.fourier P t = Contour.fourier B t) : P = B := by
  funext k
  let d (j : ℤ) := if j = -k then (1:ℝ) else 0
  have hs : Summable d := (hasSum_ite_eq (-k) (1:ℝ)).summable
  have hf (f : ℤ → ℝ) : conv d f 0 = f k := by
    simp [conv,d,ite_mul]
  have hi : Contour.fourier (conv d P) = Contour.fourier (conv d B) := by
    funext t
    rw [Contour.mul hs (summable hp),Contour.mul hs (summable hb),he]
  have h := average (conv_summable hs (summable hp))
  rw [hi,average (conv_summable hs (summable hb)),hf,hf] at h
  exact (mul_right_cancel₀ pi_pos.ne' h).symm

theorem determine (hp : Rapid P) (hb : Rapid B)
    (he : ∀ x, value c P x = value c B x) : P = B := by
  have hh := real_identity (entire hp c) (entire hb c) (fun x => by
    rw [← value_cast hp,← value_cast hb,he])
  have hz (f : ℤ → ℝ) : stretch 0 f = f := by funext k; simp [stretch]
  refine coeff_recovery hp hb fun t => ?_
  have hv := congrFun hh (pt c t)
  rwa [expand,expand,sub_self,hz,hz] at hv

end Wronskians

end
end HeatKernel.FirstFoot
