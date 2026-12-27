/-
The first two spatial derivatives of the adjacent bilinear heat equation.
-/
import FirstFoot.Jet

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Jets

open IntegerLaw Laurent Contour RayCount Sampling

structure Hirota (σ : ℝ) (p q k l : Jet) : Prop where
  zero : k.a*q.a - p.a*l.a +
    σ*(p.c*q.a - 2*p.b*q.b + p.a*q.c) = 0
  one : k.b*q.a + k.a*q.b - p.b*l.a - p.a*l.b +
    σ*(p.d*q.a - p.c*q.b - p.b*q.c + p.a*q.d) = 0
  two : k.c*q.a + 2*k.b*q.b + k.a*q.c - p.c*l.a - 2*p.b*l.b - p.a*l.c +
    σ*(p.e*q.a - 2*p.c*q.c + p.a*q.e) = 0

namespace Hirota

variable {σ v u f r : ℝ} {p q k l : Jet}

theorem swap (h : Hirota σ p q k l) : Hirota (-σ) q p l k := by
  constructor
  · linear_combination -h.zero
  · linear_combination -h.one
  · linear_combination -h.two

theorem speed (h : Hirota σ p q k l) (hp : p.Root u f) (hp' : p.b ≠ 0)
    (hq : q.b = r*q.a) (hq' : q.a ≠ 0) (hk : k.a = -v*p.b) :
    v = 2*σ*(u-r) := by
  have e := h.zero
  rw [hp.1, hp.2.1, hq, hk] at e
  apply mul_right_cancel₀ (mul_ne_zero hp' hq')
  linear_combination -e

/-- Eliminate both time jets. The logarithmic derivative of the
nonvanishing partner drops out after differentiation along the zero. -/
theorem eliminate (h : Hirota σ p q k l) (hp : p.Root u f) (hp' : p.b ≠ 0)
    (hq : q.b = r*q.a) (hq' : q.a ≠ 0) (hk : k.a = -v*p.b) :
    q.a * (k.c + v*p.d - 2*u*(k.b + v*p.c)) -
      2*p.b * (l.b + v*q.c - r*(l.a + v*q.b)) = σ*f*p.b*q.a := by
  have e₁ := h.one
  have e₂ := h.two
  rw [hp.1, hp.2.1, hq, hk] at e₁
  rw [hp.1, hp.2.2, hp.2.1, hq, hk] at e₂
  rw [hp.2.1, hq]
  rw [h.speed hp hp' hq hq' hk] at e₁ e₂ ⊢
  linear_combination e₂ - (2*u+2*r)*e₁

end Hirota

end Jets

end
end HeatKernel.FirstFoot
