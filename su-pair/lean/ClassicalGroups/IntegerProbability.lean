/-
From the integer coefficient calculus to ordinary probability distributions. Independent sums realize convolution.
-/
import ClassicalGroups.Factorization
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.MeasureTheory.Integral.Indicator

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Winding
noncomputable section

open IntegerLaw RayCount MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {n : ℕ} {T t : ℝ}

def pmf (p : IntegerLaw) : PMF ℤ :=
  ⟨fun j => ENNReal.ofReal (p.mass j),by
    have h := ENNReal.ofReal_tsum_of_nonneg p.positive p.probability.summable
    rw [p.probability.tsum_eq,ENNReal.ofReal_one] at h
    rw [h]
    exact ENNReal.summable.hasSum⟩

theorem pmf_real (p : IntegerLaw) (i : ℤ) :
    (pmf p).toMeasure.real {i} = p.mass i := by
  rw [measureReal_def,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact ENNReal.toReal_ofReal (p.positive i)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {p q : IntegerLaw} {X Y : Ω → ℤ}

def Realizes (μ : Measure Ω) (X : Ω → ℤ) (p : IntegerLaw) :=
  ∀ j : ℤ, μ.real (X ⁻¹' {j}) = p.mass j

omit [IsProbabilityMeasure μ] in
theorem Realizes.neg (h : Realizes μ X p) : Realizes μ (fun x => -X x) p.flip := by
  intro j
  rw [show (fun x => -X x) ⁻¹' {j} = X ⁻¹' {-j} by ext; simp [neg_eq_iff_eq_neg]]
  exact h (-j)

theorem realizes_zero (μ : Measure Ω) [IsProbabilityMeasure μ] :
    Realizes μ (fun _ => 0) point := by
  intro j
  by_cases h : j = 0
  · subst j
    simp [point]
  rw [show ((fun _ : Ω => (0:ℤ)) ⁻¹' {j}) = ∅ by ext; simp [Ne.symm h]]
  simp [point,h]

theorem Realizes.add (hx : Realizes μ X p) (hy : Realizes μ Y q)
    (mx : Measurable X) (my : Measurable Y) (hi : IndepFun X Y μ) :
    Realizes μ (fun x => X x + Y x) (p.plus q) := by
  intro j
  let S := fun i : ℤ => X ⁻¹' {i} ∩ Y ⁻¹' {j-i}
  have he : (fun x => X x + Y x) ⁻¹' {j} = ⋃ i, S i := by
    ext x
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_iUnion,S,Set.mem_inter_iff]
    constructor
    · exact fun h => ⟨X x,rfl,by omega⟩
    rintro ⟨i,h,k⟩
    omega
  have hd : Pairwise (Function.onFun Disjoint S) := by
    intro i k hik
    exact Set.disjoint_left.mpr fun _ hx hy => hik (Eq.trans (Eq.symm hx.1) hy.1)
  have hm : ∀ i, MeasurableSet (S i) := fun _ =>
    (mx (measurableSet_singleton _)).inter (my (measurableSet_singleton _))
  rw [he,measureReal_def,measure_iUnion hd hm,ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _)]
  refine tsum_congr fun i => ?_
  dsimp only [S]
  rw [hi.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton _) (measurableSet_singleton _),
    ENNReal.toReal_mul]
  exact congrArg₂ (·*·) (hx i) (hy (j-i))
end
end HeatKernel.FirstFoot.Winding
