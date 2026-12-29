/-
Pair the two signs of a root. All terms with the root perpendicular to the tangent contribute zero.
-/
import PolarHeat.SmallSlope
import PolarHeat.FootRise
import PolarHeat.RootMass

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {L H Q : Submodule ℤ V} {G : ℝ → V → ℝ} {x v w z ξ : V}
    {X : Type*} [MetricSpace X] {K : ℝ → X → X → ℝ} {M : LocalFlats X L}


open PDE

def slopeTest (x v a : V) := fSlope ⟪a,x⟫ * ⟪a,v⟫

lemma slope_even (x v : V) : Function.Even (slopeTest x v) := by
  intro a
  rw [slopeTest,slopeTest,inner_neg_left,inner_neg_left,fSlope_neg,neg_mul_neg]

lemma slope_zero (x v : V) : slopeTest x v 0 = 0 := by simp [slopeTest]

lemma slope_add (x v a b : V) : slopeTest x v (a+b) =
    fSlope (⟪a,x⟫+⟪b,x⟫)*(⟪a,v⟫+⟪b,v⟫) := by simp only [slopeTest,inner_add_left]

lemma slope_sub (x v a b : V) : slopeTest x v (a-b) =
    fSlope (⟪a,x⟫-⟪b,x⟫)*(⟪a,v⟫-⟪b,v⟫) := by simp only [slopeTest,inner_sub_left]

lemma slope_sum {ι : Type} [Fintype ι] (R : ι → Factor V) (x v : V) :
    2 * ampSlope R x v = PDE.mass R (slopeTest x v) := by
  rw [ampSlope,mul_sum]
  exact sum_congr rfl fun i _ => by unfold slopeTest;ring

lemma f_zero : fSlope 0 = 0 := by norm_num [fSlope,cot_eq_cos_div_sin]
end
end PolarHeat
