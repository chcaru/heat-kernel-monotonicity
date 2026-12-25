/-
Group the determinant expansion by the sum of the integer lifts.
-/
import FirstFoot.LatLiftSum

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Lattice

open ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {n : ℕ} {r : Orders n} {u : Vec n} {t : ℝ}

abbrev Fiber (n : ℕ) (k : ℤ) := {v : Fin n → ℤ // ∑ i, v i = k}

def level (r : Orders n) (t : ℝ) (u : Vec n) (k : ℤ) :=
  ∑' v : Fiber n k, lifted r t u v.val

theorem level_sum (hc : Complete r u) (ht : 0 < t) (k : ℤ) :
    HasSum (fun v : Fiber n k => lifted r t u v.val) (level r t u k) := by
  have hh := (lifted_sum 0 hc ht 0).summable.subtype (fun v => ∑ i, v i = k)
  apply Summable.hasSum
  simpa [Function.comp_def,weight,wave] using hh

theorem weight_prod (σ : ℕ) (u : Vec n) (x : ℝ) (k : ℤ) (v : Fiber n k) :
    (∏ i, weight σ (u i) x (v.val i)) =
      wave σ k * exp ((k+∑ i, u i)*x) := by
  simp only [weight,prod_mul_distrib,wave_total,← exp_sum,← sum_mul,sum_add_distrib,
    ← Int.cast_sum,v.property]

theorem grouped (σ : ℕ) (hc : Complete r u) (ht : 0 < t) (x : ℝ) :
    HasSum (fun k : ℤ => exp ((k+∑ i, u i)*x) * (wave σ k * level r t u k))
      (moments σ r u t x).det := by
  have he := (lifted_sum σ hc ht x).tsum_fiberwise (fun v => ∑ i, v i)
  refine he.congr_fun fun k => ?_
  rw [mul_left_comm,level,← mul_assoc,← tsum_mul_left]
  refine tsum_congr fun v => ?_
  rw [weight_prod σ u x k v,mul_comm (wave σ k)]

end Lattice

end
end HeatKernel.FirstFoot
