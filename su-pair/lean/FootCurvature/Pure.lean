/-
Dividing each turn derivative by inverse time leaves only
multiplication by minus twice the corresponding nearest lift.
-/
import FootCurvature.Initial

open Finset Filter Real
open scoped Topology

namespace HeatKernel.FirstFoot.FootCurvature
noncomputable section

open IntegerLaw Laurent Gaussian Wronskians Contour Sampling Terminal

variable {c v y a b u w : ℝ} {d r k : ℕ} {P Q : ℝ → Coeff}
variable {F G : ℝ → ℝ → ℝ} {A B : ℝ → ℝ}

theorem Response.agree (h : Response c d F a b)
    (he : ∀ᶠ t in atTop, ∀ x, F t x = G t x) : Response c d G a b := by
  obtain ⟨A,ha,P,hp,h⟩ := h
  refine ⟨_,ha,_,hp,?_⟩
  filter_upwards [he,h] with t ht hs
  exact fun x => (ht x).symm.trans (hs x)

theorem Response.scalar (h : Response c d F a b) (hu : Tendsto B atTop (𝓝 u)) :
    Response c d (fun t x => B t * F t x) (u*a) (u*b) := by
  obtain ⟨A,ha,h⟩ := h
  exact ⟨_,hu.mul ha,h.scalar hu⟩

theorem propagated (σ : ℕ) {z : ℝ}
    (h : ∀ k, Response c 0 (row σ y v 0 k) (y^k) z) (r k : ℕ) :
    Response c 0 (row σ y v r k) ((-2*y)^r * y^k) ((-2)^r * z) := by
  induction r generalizing k with
  | zero => simpa only [pow_zero,one_mul] using h k
  | succ r ih =>
    have hh := ((ih (k-1)).scalar (tendsto_inv_atTop_zero.const_mul (k:ℝ))).add
      ((ih (k+1)).smul (-2))
    rw [mul_zero,zero_mul,zero_mul,zero_add,zero_add,
      show -2 * ((-2*y)^r * y^(k+1)) = (-2*y)^(r+1)*y^k by rw [pow_succ,pow_succ]; ring,
      show -2 * ((-2:ℝ)^r * z) = (-2:ℝ)^(r+1) * z by rw [pow_succ]; ring] at hh
    apply hh.agree
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    intro x
    simp only [row,pureColumn,lowering,LinearMap.coe_mk,AddHom.coe_mk,act,pow_succ]
    field_simp
    ring

theorem other_response (σ k r : ℕ) (hv' : v < 1) (hy : 0 < y) (hu : y < v) :
    Response (1-v) 0 (row σ y v r k) ((-2*y)^r * y^k) 0 := by
  simpa only [mul_zero] using propagated (c := 1-v) σ
    (fun k => (positive_lead σ k hv' hy hu).response) r k

end
end HeatKernel.FirstFoot.FootCurvature
