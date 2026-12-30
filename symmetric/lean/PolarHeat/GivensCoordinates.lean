/-
A plane rotation eliminates one chosen coordinate and preserves every transverse coordinate.
-/
import PolarHeat.GivensUnit

open Filter Matrix
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open CartanMatrix MatrixFlow

namespace ThreePlane

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {p q j : ι} (x : EuclideanSpace ℝ ι)

lemma unit_inner (i : ι) : ⟪unit i,x⟫ = x i := by
  rw [unit,EuclideanSpace.inner_single_left,map_one,one_mul]

lemma read_coord (A : Op (EuclideanSpace ℝ ι)) (i : ι) :
    A x i = ⟪star A (unit i),x⟫ := by
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left,unit_inner]

lemma givens_other (hp : j ≠ p) (hq : j ≠ q) (t : ℝ) : givens p q t x j = x j := by
  rw [read_coord,givens_star,givens_fix hp hq,unit_inner]

lemma eliminate (h : p ≠ q) : ∃ t : ℝ, givens p q t x q = 0 := by
  let f (t : ℝ) := givens p q t x q
  have form (t : ℝ) : f t = Real.cos t * x q + Real.sin t * x p := by
    unfold f
    rw [read_coord,givens_star,givens_second h,Real.cos_neg,Real.sin_neg,neg_neg,
      inner_add_left,real_inner_smul_left,real_inner_smul_left,unit_inner,unit_inner]
  have hc : Continuous f := by
    rw [funext form]
    exact (Real.continuous_cos.mul continuous_const).add (Real.continuous_sin.mul continuous_const)
  have hz : f 0 = x q := by rw [form];simp
  have ht : f Real.pi = -x q := by rw [form];simp
  rcases le_total 0 (x q) with hx|hx
  · exact intermediate_value_univ Real.pi 0 hc (show 0 ∈ Set.Icc _ _ by rw [hz,ht];constructor <;> linarith)
  exact intermediate_value_univ 0 Real.pi hc (show 0 ∈ Set.Icc _ _ by rw [hz,ht];constructor <;> linarith)

end ThreePlane
end
end PolarHeat
