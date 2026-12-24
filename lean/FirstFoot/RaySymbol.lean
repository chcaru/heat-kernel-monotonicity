/-
Evaluation of a normalized Laurent difference at an arbitrary real tilt.
-/
import FirstFoot.RayWindow

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace RayCount

open IntegerLaw Laurent Contour

variable {p q : IntegerLaw} {x t a c : ℝ}

theorem fourier_scale (b : ℝ) (f : ℤ → ℝ) (t : ℝ) :
    fourier (b • f) t = (b:ℂ) * fourier f t := by
  rw [fourier,fourier,← tsum_mul_left]
  exact tsum_congr fun i => by simp [mul_assoc]

theorem transform (p : IntegerLaw) (t : ℝ) :
    (fourier p.mass t).re = p.evenPart t ∧ (fourier p.mass t).im = p.oddPart t :=
  ⟨(real_modes p.probability.summable t).unique (p.cosine t),
   (imaginary_modes p.probability.summable t).unique (p.sine t)⟩

theorem polar (hp : p.Faces t a) :
    ∃ b : ℝ, 0 < b ∧ fourier p.mass t = b * cis a := by
  obtain ⟨b,hb⟩ := hp
  refine ⟨b,hb.pos,Complex.ext ?_ ?_⟩
  · simp [cis,Complex.exp_re,(transform p t).1,hb.re]
  simp [cis,Complex.exp_im,(transform p t).2,hb.im]

def factor (x t : ℝ) := 1 - (exp x:ℂ)*tone t (-1)

theorem factor_polar (ht : t ∈ Heights) (x : ℝ) :
    ∃ b : ℝ, 0 < b ∧ factor x t = b * cis (atom (π-t) x) := by
  obtain ⟨b,hb,he⟩ := polar (bern_face (supplement ht) x)
  refine ⟨(1+exp x)*b,by positivity,?_⟩
  rw [Complex.ofReal_mul, mul_assoc,← he]
  apply Complex.ext
  · simp [factor,tone,Complex.exp_re,(transform _ _).1,bern_cos]
    field_simp
    ring
  simp [factor,tone,Complex.exp_re,Complex.exp_im,(transform _ _).2,bern_sin]
  field_simp

theorem diff_eval (p : IntegerLaw) (x t : ℝ) :
    fourier (diff p (exp x)) t = factor x t * fourier p.mass t := by
  have h := modes p.probability.summable t
  have hs := (Equiv.addRight (1:ℤ)).hasSum_iff.mpr h
  rw [factor,sub_mul,one_mul]
  refine HasSum.tsum_eq ((h.sub (hs.mul_left ((exp x:ℂ)*tone t (-1)))).congr_fun fun k => ?_)
  simp only [Function.comp_apply,show (Equiv.addRight (1:ℤ)) k = k+1 from rfl,diff,Complex.ofReal_sub,Complex.ofReal_mul]
  have he : tone t k = tone t (k+1) * tone t (-1) := by rw [← tone_add]; simp
  rw [he]
  ring

theorem eval_at (h : Change (x-c) p q) (d t : ℝ) :
    ∃ b : ℝ, 0 < b ∧ series c (diff p (exp (d-c))) (pt x t) =
      b * (factor (d-x) t * fourier q.mass t) := by
  obtain ⟨b,hb,he⟩ := h
  refine ⟨b,hb,?_⟩
  have hs : stretch (x-c) (diff p (exp (d-c))) = b • diff q (exp (d-x)) := by
    funext k
    have hu : ∀ i : ℤ, exp (i*(x-c))*p.mass i = b*q.mass i := fun i => congrFun he i
    simp only [stretch,diff,Pi.smul_apply,smul_eq_mul]
    rw [mul_sub,hu,mul_sub b,mul_left_comm b (exp _),← hu (k+1),
      ← mul_assoc (exp _) (exp _),← mul_assoc (exp (d-x)) (exp _),
      ← exp_add,← exp_add,Int.cast_add,Int.cast_one]
    ring_nf
  rw [expand,hs,fourier_scale,diff_eval]

theorem diff_polar (h : Change (x-c) p q) (ht : t ∈ Heights) (hf : q.Faces t a) (d : ℝ) :
    ∃ b : ℝ, 0 < b ∧ series c (diff p (exp (d-c))) (pt x t) =
      b * cis (atom (π-t) (d-x) + a) := by
  obtain ⟨b,hb,he⟩ := eval_at h d t
  obtain ⟨v,hv,hv'⟩ := factor_polar ht (d-x)
  obtain ⟨w,hw,hw'⟩ := polar hf
  refine ⟨b*v*w,by positivity,?_⟩
  rw [he,hv',hw']
  simp only [cis,Complex.ofReal_add,Complex.ofReal_mul,add_mul,Complex.exp_add]
  ring

end RayCount

end
end HeatKernel.FirstFoot
