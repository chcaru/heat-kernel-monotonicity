/-
Subtract the two bilinear heat equations before dividing by the common lower determinant.
-/
import FirstFoot.MixedSpatial

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Mixed

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

open Jets

variable {m : ℕ} {t y : ℝ}

def lower (m : ℕ) := common m (m+1)

theorem paired (hm : 0 < m) (y : ℝ) :
    Bilinear 1 (upper m y).wr (lower m).wr ∧
    Bilinear 1 (tangent m y).wr (lower m).wr := by
  cases m with
  | zero => omega
  | succ m =>
    simp only [upper,tangent,bank,skip]
    exact ⟨Heat.bilinear _,Heat.bilinear _⟩

def combine (y d p p₁ b b₁ b₂ u u₁ v : ℝ) :=
  d + (y^2*b + 2*y*b₁ + b₂) + 2*(y*p+p₁) + 2*u*(p+b₁+y*b) +
    u*(u*b) - u₁*b - v*b

theorem reduce {a y u u₁ v q d p p₁ b b₁ b₂ : ℝ}
    (ha : a ≠ 0) (hq : q ≠ 0)
    (he : a*d*q - a*b*(v*q) + (2*(a*((y+1)*p+p₁)) +
      a*((y+1)^2*b + 2*(y+1)*b₁ + b₂))*q -
      2*(a*p + a*((y+1)*b+b₁))*((1-u)*q) + a*b*(((1-u)^2-u₁)*q) = 0) :
    combine y d p p₁ b b₁ b₂ u u₁ v = 0 := by
  apply mul_left_cancel₀ (mul_ne_zero ha hq)
  unfold combine
  linear_combination he

theorem subtract_eq (hm : 0 < m) (ht : 0 < t) (y x k : ℝ) :
    (((tangent m y).wr.K t x).a-k*((upper m y).wr.K t x).a)*(lower m).eval t x -
    ((tangent m y).eval t x-k*(upper m y).eval t x)*((lower m).wr.K t x).a +
    (((tangent m y).wr.P t x).c-k*((upper m y).wr.P t x).c)*(lower m).eval t x -
    2*(((tangent m y).wr.P t x).b-k*((upper m y).wr.P t x).b)*((lower m).wr.P t x).b +
    ((tangent m y).eval t x-k*(upper m y).eval t x)*((lower m).wr.P t x).c = 0 := by
  have h := (paired hm y).1 t ht x
  have h' := (paired hm y).2 t ht x
  unfold heat at h h'
  unfold Heat.eval
  linear_combination h' - k*h

end Mixed

end
end HeatKernel.FirstFoot
