/-
Tangential derivative of the smooth part of the Jacobian. Roots constant in the test direction drop out before taking any limit.
-/
import PolarHeat.ConeMoments
import PolarHeat.JacobiField

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Face
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {X : Type} [TopologicalSpace X]

open PDE
open scoped ContDiff

variable {ι : Type} [Fintype ι] {R : ι → Factor V} {P : Patch V X}
    {q d y x : V} {G : ℝ → V → ℝ} {ε : ℝ}


def jac (R : ι → Factor V) (x d : V) :=
  ∑ i, (R i).m / 2 * (π * cot (π * ⟪(R i).a,x⟫)) * ⟪(R i).a,d⟫

def rational (R : ι → Factor V) (d x : V) :=
  ∑ i, (R i).m / 2 * ⟪(R i).a,d⟫ / ⟪(R i).a,x⟫

lemma conjugate_slope (R : ι → Factor V) (x d : V) :
    jac R x d + ampSlope R x d = rational R d x := by
  unfold jac ampSlope rational
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold fSlope
  ring

lemma rational_scale (R : ι → Factor V) (q d : V) (a : ℝ) (ha : a ≠ 0) :
    a * rational R d (a • q) = rational R d q := by
  simp only [rational,real_inner_smul_right,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [div_mul_eq_div_div,mul_div_assoc',mul_div_cancel₀ _ ha]

def Tangent (R : ι → Factor V) (x d : V) :=
  ∀ i, sin (π*⟪(R i).a,x⟫) = 0 → ⟪(R i).a,d⟫ = 0

lemma Tangent.near (h : Tangent R x d) : ∀ᶠ z in 𝓝 x, Tangent R z d := by
  unfold Tangent
  rw [eventually_all]
  intro i
  by_cases he : ⟪(R i).a,d⟫ = 0
  · exact Eventually.of_forall fun _ _ => he
  have hs : sin (π*⟪(R i).a,x⟫) ≠ 0 := mt (h i) he
  exact ((show Continuous (fun z => sin (π*⟪(R i).a,z⟫)) by fun_prop).continuousAt.eventually_ne
    hs).mono fun _ hv h' => (hv h').elim

lemma Tangent.jac_continuous (h : Tangent R x d) :
    ContinuousAt (fun y => jac R y d) x := by
  apply tendsto_finsetSum
  intro i _
  by_cases he : ⟪(R i).a,d⟫ = 0
  · simp [he]
  have hs : sin (π*⟪(R i).a,x⟫) ≠ 0 := mt (h i) he
  simp only [Real.cot_eq_cos_div_sin]
  apply ContinuousAt.tendsto
  fun_prop (disch := exact hs)

lemma Tangent.rational_continuous (h : Tangent R x d) :
    ContinuousAt (rational R d) x := by
  unfold rational
  apply tendsto_finsetSum
  intro i _
  by_cases he : ⟪(R i).a,d⟫ = 0
  · simp [he]
  exact continuousAt_const.div (by fun_prop) (fun hz => he (h i (by simp [hz])))


/-- Interior Jacobian, divided by all incident wall factors. The latter
stay constant in the tangential direction. Real.log takes log of the
absolute value and the zero terms in the difference are harmless. -/
def logDensity (R : ι → Factor V) (x : V) :=
  ∑ i, (R i).m / 2 * log (sin (π * ⟪(R i).a,x⟫))

lemma Tangent.deriv (h : Tangent R x d) :
    HasDerivAt (fun a : ℝ => logDensity R (x+a • d)) (jac R x d) 0 := by
  apply HasDerivAt.fun_sum
  intro i _
  simp only [inner_add_right,real_inner_smul_right]
  by_cases he : ⟪(R i).a,d⟫ = 0
  · simpa only [he,mul_zero,add_zero] using! hasDerivAt_const (0:ℝ)
      ((R i).m / 2 * log (sin (π * ⟪(R i).a,x⟫)))
  have hv : sin (π*⟪(R i).a,x⟫) ≠ 0 := mt (h i) he
  have hh := (((hasDerivAt_id' (0:ℝ)).mul_const ⟪(R i).a,d⟫).const_add
    ⟪(R i).a,x⟫).const_mul π
  apply (((hh.sin).log (by simpa using hv)).const_mul ((R i).m / 2)).congr_deriv
  simp only [Real.cot_eq_cos_div_sin,zero_mul,add_zero,one_mul]
  ring
end
end PolarHeat.Face
