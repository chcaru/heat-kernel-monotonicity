/-
A second difference of the heat kernel is bounded by the drop
from the identity. Apply the convolution square inequality to
the sum of the half-time density and one of its translates.
-/
import MatrixHeat.TwoPoint

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians

variable {n : ℕ}

open MeasureTheory
variable {s t : ℝ}

theorem cyclic (hn : 0 < n) (ht : 0 < t) (g b : SU n) :
    density t (g*b) = density t (b*g) := by
  apply density_conjugate hn ht _ _ ⟨g.val,(Matrix.mem_specialUnitaryGroup_iff.mp g.property).1⟩
  exact mul_assoc g.val b.val g.val

theorem overlap (hn : 0 < n) (hs : 0 < s) (ht : 0 < t) (g b : SU n) :
    (∫ x, density s (g*x) * density t (b*x) ∂haar hn) = density (s+t) (b*g⁻¹) := by
  rw [← integral_mul_left_eq_self (μ := haar hn)
    (fun x => density s (g*x) * density t (b*x)) g⁻¹]
  simp only [← mul_assoc,mul_inv_cancel,one_mul]
  exact MatrixHeat.product hn hs ht _

theorem overlap_sum (hn : 0 < n) (ht : 0 < t) (g b : SU n) :
    (∫ x, (density t x + density t (g*x)) * (density t (b*x) + density t (g*(b*x))) ∂haar hn) =
    density (t+t) b + density (t+t) (g*b) +
      (density (t+t) (g*b⁻¹) + density (t+t) b) := by
  have hc := density_cont hn ht
  have hu (u : SU n) : Continuous (fun x => density t (u*x)) :=
    hc.comp (continuous_const.mul continuous_id)
  have hi (u v : SU n) : Integrable (fun x => density t (u*x) * density t (v*x)) (haar hn) :=
    haar_integrable hn ((hu u).mul (hu v))
  have hj (u : SU n) : Integrable (fun x => density t x * density t (u*x)) (haar hn) :=
    haar_integrable hn (hc.mul (hu u))
  simp only [← mul_assoc,add_mul]
  simp only [mul_add]
  rw [integral_add ((hj b).fun_add (hj (g*b))) ((hi g b).fun_add (hi g (g*b))),
    integral_add (hj b) (hj _),integral_add (hi g _) (hi g _),
    MatrixHeat.product hn ht ht,MatrixHeat.product hn ht ht,overlap hn ht ht,overlap hn ht ht,
    ← inversion hn (add_pos ht ht) (b*g⁻¹),mul_inv_rev,inv_inv,
    cyclic hn (add_pos ht ht) (g*b) g⁻¹,inv_mul_cancel_left]

theorem differences (hn : 0 < n) (ht : 0 < t) (g b : SU n) :
    density t (g*b) + density t (g*b⁻¹) + 2 * density t b ≤
      2 * density t g + 2 * density t (1 : SU n) := by
  have hs := half_pos ht
  have hc := density_cont hn hs
  have he := haar_amgm hn b (f := fun x => density (t/2) x + density (t/2) (g*x))
    (hc.add (hc.comp (continuous_const.mul continuous_id)))
  have hi := overlap_sum hn hs g 1
  simp only [one_mul,inv_one,mul_one] at hi
  rw [overlap_sum hn hs,hi,add_halves] at he
  linarith

theorem half_convex (hn : 0 < n) (hs : 0 < s) (ht : 0 < t) :
    2 * density ((s+t)/2) (1 : SU n) ≤ density s (1 : SU n) + density t (1 : SU n) := by
  have ha := half_pos hs
  have hb := half_pos ht
  have h₁ := density_cont hn ha
  have h₂ := density_cont hn hb
  have hi : Integrable (fun x => density (s/2) x * density (s/2) x) (haar hn) :=
    haar_integrable hn (h₁.mul h₁)
  have hj : Integrable (fun x => density (t/2) x * density (t/2) x) (haar hn) :=
    haar_integrable hn (h₂.mul h₂)
  have hk : Integrable (fun x => density (s/2) x * density (t/2) x) (haar hn) :=
    haar_integrable hn (h₁.mul h₂)
  have he : (∫ x, density (s/2) x * density (t/2) x + density (s/2) x * density (t/2) x ∂haar hn) ≤
      ∫ x, density (s/2) x * density (s/2) x + density (t/2) x * density (t/2) x ∂haar hn := by
    refine integral_mono (hk.add hk) (hi.add hj) ?_
    intro x
    nlinarith [sq_nonneg (density (s/2) x - density (t/2) x)]
  have hst := MatrixHeat.product hn ha hb (1 : SU n)
  have hss := MatrixHeat.product hn ha ha (1 : SU n)
  have htt := MatrixHeat.product hn hb hb (1 : SU n)
  simp only [one_mul,add_halves] at hst hss htt
  rw [integral_add hk hk,integral_add hi hj,hst,hss,htt] at he
  rwa [add_div,two_mul]

end
end HeatKernel.FirstFoot.CommonRay
