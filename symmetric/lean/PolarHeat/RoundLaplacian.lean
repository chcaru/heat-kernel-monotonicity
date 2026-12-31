/-
The ambient Euclidean Laplacian is twice the trace. This also gives harmonicity in the usual Mathlib definition.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import PolarHeat.RoundTraceForm

open MeasureTheory Metric Finset Filter Module
open scoped RealInnerProductSpace Topology ContDiff

namespace PolarHeat.Round.Harmonics
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {u v w : V}

open InnerProductSpace
open scoped Laplacian
variable (A : V →L[ℝ] V)

omit [FiniteDimensional ℝ V] in
lemma diagonal_second (B : V →L[ℝ] V →L[ℝ] ℝ) (x y : V) :
    iteratedFDeriv ℝ 2 (fun v => B v v) x ![y,y] = 2 * B y y := by
  have hd : fderiv ℝ (fun v => B v v) = ⇑(B + B.flip) := by
    funext v
    have hu := (B.hasFDerivAt (x := v)).clm_apply (hasFDerivAt_id v)
    refine hu.fderiv.trans ?_
    ext w
    simp [ContinuousLinearMap.flip_apply]
  rw [iteratedFDeriv_two_apply,hd,(B + B.flip).fderiv]
  simp [two_mul]

theorem laplace_quad (x : V) : Δ (quadratic A) x = 2 * tr A := by
  let B : V →L[ℝ] V →L[ℝ] ℝ := (innerSL ℝ).comp A
  have he : quadratic A = fun v => B v v := by
    funext v
    exact real_inner_comm _ _
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (stdOrthonormalBasis ℝ V),
    trace_eq,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [he,diagonal_second]

theorem harmonic_iff (x : V) : HarmonicAt (quadratic A) x ↔ tr A = 0 := by
  constructor
  · intro h
    have he : Δ (quadratic A) x = 0 := h.2.self_of_nhds
    rw [laplace_quad] at he
    linarith
  intro ht
  refine ⟨(contDiff_id.inner ℝ A.contDiff).contDiffAt,?_⟩
  exact Eventually.of_forall (fun y => by rw [laplace_quad,ht,mul_zero];rfl)

theorem harmonic_linear (x y : V) : HarmonicAt (fun v => ⟪x,v⟫) y := by
  let B : V →L[ℝ] ℝ := innerSL ℝ x
  change HarmonicAt B y
  refine ⟨B.contDiff.contDiffAt,Eventually.of_forall (fun z => ?_)⟩
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (stdOrthonormalBasis ℝ V)]
  apply sum_eq_zero
  intro i _
  rw [iteratedFDeriv_two_apply,show fderiv ℝ B = Function.const V B from funext (fun _ => B.fderiv),
    fderiv_const]
  rfl

end
end PolarHeat.Round.Harmonics
