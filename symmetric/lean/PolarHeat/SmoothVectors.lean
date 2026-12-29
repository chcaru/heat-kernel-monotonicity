/-
Every vector with a continuous orbit in a finite-dimensional unitary
representation is a smooth vector. Use a short convolution and closedness.
-/
import PolarHeat.TranslationAction
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

open MeasureTheory Metric
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

namespace UnitaryOrbit

variable (U : V → E ≃ₗᵢ[ℂ] E)

/-- Differentiability at zero is all that the generator construction needs. -/
def domain : Submodule ℂ E where
  carrier := {a | DifferentiableAt ℝ (fun x => U x a) 0}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq,map_add] at *
    exact ha.add hb
  smul_mem' c a ha := by
    simp only [Set.mem_setOf_eq,map_smul] at *
    exact ha.const_smul c

lemma regular (h : ∀ x y : V, ∀ a, U (x+y) a = U x (U y a))
    (a : E) (h₀ : U 0 a = a) (ha : Continuous fun x => U x a) :
    DifferentiableAt ℝ (fun x => U x a) 0 := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℂ E
  borelize V
  let f := fun x => U x a
  suffices a ∈ closure (domain U : Set E) by
    rw [(domain U).closed_of_finiteDimensional.closure_eq] at this
    exact this
  rw [Metric.mem_closure_iff]
  intro ε he
  obtain ⟨δ,hd,hl⟩ := Metric.continuous_iff.mp ha 0 (ε/2) (half_pos he)
  let φ : ContDiffBump (0:V) := ⟨δ/2,δ,half_pos hd,half_lt_self hd⟩
  let μ : Measure V := Measure.addHaar
  let g := convolution (φ.normed μ) f (ContinuousLinearMap.lsmul ℝ ℝ) μ
  have hg : ContDiff ℝ ∞ g := φ.hasCompactSupport_normed.contDiff_convolution_left _
    φ.contDiff_normed (ha.locallyIntegrable (μ := μ))
  have hj : dist (g 0) (f 0) ≤ ε/2 :=
    φ.dist_normed_convolution_le ha.aestronglyMeasurable fun _ hx => (hl _ hx).le
  rw [show f 0 = a from h₀,dist_comm] at hj
  refine ⟨g 0,?_,hj.trans_lt (half_lt_self he)⟩
  change DifferentiableAt ℝ (fun x => U x (g 0)) 0
  suffices (fun x => U x (g 0)) = g by
    rw [this]; exact hg.differentiable (by simp) 0
  funext x
  change (U x).toLinearIsometry (g 0) = g x
  unfold g
  rw [convolution_def,← LinearIsometry.integral_comp_comm,convolution_def]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [ContinuousLinearMap.lsmul_apply,LinearIsometryEquiv.coe_toLinearIsometry,
    f,← Complex.coe_smul,map_smul,zero_add,← h,sub_eq_add_neg]

end UnitaryOrbit
end
end PolarHeat
