/-
Bound every second exponential derivative from above by the
half-time diagonal value times twice the squared speed over t.
The PDE controls the sum on the adapted frame.
-/
import CommonRay.Directions

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Geometric

variable {n : ℕ}

open MetricHeat
variable {t : ℝ} {X : Mat n}

theorem unit_bending (hn : 0 < n) (ht : 0 < t) (hX : Tangent X) (hp : pairing X X = 1) :
    deriv (fun s => density s (1:SU n)) t ≤ bending hn X t 1 := by
  let b : Fin n := ⟨0,hn⟩
  let B := adapted X (canonical n)
  have hf := adapted_frame (canonical_frame b) hX hp
  rw [((equation hn hf).heat t ht 1).deriv,MatrixHeat.rate,hf.operator_eq b (extend hn ht),
    hf.laplace b (extend hn ht).smooth,Complex.re_sum]
  change (∑ i, bending hn (B i) t 1) ≤ _
  rw [Fintype.sum_option]
  exact add_le_of_nonpos_right (sum_nonpos fun i _ => peak_bending hn ht (hf.tangent (some i)))

theorem bending_scale (hn : 0 < n) (ht : 0 < t) (X : Mat n) (r : ℝ) (g : SU n) :
    bending hn (r • X) t g = r^2 * bending hn X t g := by
  have he (Y : Mat n) : square (field hn t) g.val Y =
      quadratic (field hn t) g.val Y Y := square_eq (extend hn ht).smooth _ _
  rw [bending,bending,he,he,map_smul,map_smul,LinearMap.smul_apply,
    Complex.smul_re,Complex.smul_re,smul_eq_mul,smul_eq_mul,sq,mul_assoc]

theorem hessian (hn : 0 < n) (ht : 0 < t) (hX : Tangent X) (g : SU n) :
    bending hn X t g ≤ cost X * (2 * density (t/2) (1:SU n) / t) := by
  have hp : 0 ≤ cost X := (speedSq_nonneg X).trans_eq (pairing_self hX).symm
  rcases hp.eq_or_lt with hz|hp
  · have he : X = 0 := speed_zero ((pairing_self hX).symm.trans hz.symm)
    have hh := bending_scale hn ht X 0 g
    rw [zero_smul,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul] at hh
    rw [← hz,he,hh,zero_mul]
  obtain ⟨Y,hY,hy,he⟩ := unit_projection hX hp
  have hl : bending hn Y t g ≤ 2 * density (t/2) (1:SU n) / t :=
    (bending_upper hn ht hY g).trans
      ((neg_le_neg (unit_bending hn ht hY hy)).trans (diagonal_rate hn ht))
  have hs := bending_scale hn ht Y (√(cost X)) g
  rw [← he,Real.sq_sqrt hp.le] at hs
  rw [hs]
  exact mul_le_mul_of_nonneg_left hl hp.le

end
end HeatKernel.FirstFoot.CommonRay
