/-
Likelihood-ratio comparison at different radii of two ordered rows of zeros.
-/
import FirstFoot.SlopeShift

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SlopeLimit

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling DualHeat
open Complex (I)

variable {X Z a b : Coeff} {x z : ℝ}

theorem flip_order {p q : IntegerLaw} (h : Matched p q) : Matched q.flip p.flip := by
  refine ⟨h.upper.flip,h.lower.flip,?_⟩
  intro i j hij
  change q.mass (-i) * p.mass (-j) ≥ q.mass (-j) * p.mass (-i)
  simpa only [mul_comm] using h.order _ _ (neg_lt_neg hij)

theorem tilted_order (hX : Tails X) (hZ : Tails Z) (h : ∀ i, X i-x ≤ Z i-z) :
    Matched (hZ.law z) (hX.law x) := by
  apply (hZ.active z).matched (hX.active x)
  intro j
  apply Matched.plus
  · apply match_bern
    rw [exp_le_exp,rightArg,rightArg]
    linarith only [h (j+1)]
  exact flip_order (match_bern _ _ (exp_le_exp.mpr (h (-(j:ℤ)))))

theorem scale_order {r s : ℝ} (h : Below a b) (hr : 0 < r) (hs : 0 < s) :
    Below (r • a) (s • b) := by
  intro i j hij
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [mul_mul_mul_comm r _ s,mul_mul_mul_comm r _ s]
  exact mul_le_mul_of_nonneg_left (h i j hij) (mul_pos hr hs).le

theorem product_order (hX : Tails X) (hZ : Tails Z) (h : ∀ i, X i + z ≤ Z i) :
    Below (stretch z (hZ.law 0).mass) (hX.law 0).mass := by
  obtain ⟨r,hr,he⟩ := hZ.swap z 0
  rw [sub_zero] at he
  have hq := (tilted_order (x := 0) (z := z) hX hZ fun i => by linarith only [h i]).order
  rw [he]
  simpa only [one_smul] using scale_order hq hr one_pos

end SlopeLimit

end
end HeatKernel.FirstFoot
