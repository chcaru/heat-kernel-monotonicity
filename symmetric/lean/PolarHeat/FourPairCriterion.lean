/-
A test on the twelve displayed short roots is equivalent to a test on every signed pair.
-/
import PolarHeat.FourRows
import PolarHeat.ExactDualGrid
import PolarHeat.AllD4
import PolarHeat.TypeAPeriod

open Filter Metric Finset Real MeasureTheory Module
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Enlarged
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y z u v : V} {r : ℝ} {S L : Submodule ℤ V}

open Four ClassicalType
variable {b : Fin 4 → V} {a : Fin 4 → V} {P : V → Prop}

def shortTest (a : Fin 4 → V) (P : V → Prop) :=
  short (a 0) (a 1) (a 2) (a 3) (RootTest.miss P) = 0

def longTest (a : Fin 4 → V) (P : V → Prop) :=
  long (a 0) (a 1) (a 2) (a 3) (RootTest.miss P) = 0

omit [InnerProductSpace ℝ V] in
theorem short_iff (hp : RootTest P) :
    shortTest a P ↔ ∀ i j, i ≠ j → P (a i - a j) ∧ P (a i + a j) := by
  let F := fun i j => if i = j then 0 else pair (RootTest.miss P) (a i) (a j)
  have hn (i j) : 0 ≤ F i j := by
    unfold F
    split
    · exact le_rfl
    exact add_nonneg (RootTest.ge ..) (RootTest.ge ..)
  have he : shortTest a P ↔ ∑ i, ∑ j, F i j = 0 := by
    unfold F shortTest
    rw [short_rows a (RootTest.even hp)]
    simp
  rw [he,Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hn i j))]
  simp only [Finset.mem_univ,forall_true_left]
  apply forall_congr'
  intro i
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn i j)]
  simp [F,ite_eq_left_iff,RootTest.pairs]
end
end PolarHeat.Enlarged
