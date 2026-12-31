/-
A triangular integral splitting of the simply laced Gram form.
-/
import PolarHeat.SevenCoefficients

open Finset Real Filter
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Seven
noncomputable section

open Exceptional
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a : Fin 7 → V} {x y z u v : V} {i j : Fin 7}

def lower (i j : Fin 7) : ℤ := if i = j then 1 else if i < j then cartan i j else 0

lemma lower_sym (i j : Fin 7) : lower i j + lower j i = cartan i j := by
  exact (by decide +kernel : ∀ i j : Fin 7, lower i j + lower j i = cartan i j) i j

def pairing (l r : Row 7) : ℤ := ∑ i,∑ j,lower i j*l i*r j

lemma pairing_add_left (l r t : Row 7) : pairing (l+r) t = pairing l t + pairing r t := by
  simp only [pairing,Pi.add_apply,mul_add,add_mul,sum_add_distrib]

lemma pairing_add_right (l r t : Row 7) : pairing l (r+t) = pairing l r + pairing l t := by
  simp only [pairing,Pi.add_apply,mul_add,sum_add_distrib]

lemma pairing_neg_left (l r : Row 7) : pairing (-l) r = -pairing l r := by
  simp only [pairing,Pi.neg_apply,mul_neg,neg_mul,sum_neg_distrib]

lemma pairing_neg_right (l r : Row 7) : pairing l (-r) = -pairing l r := by
  simp only [pairing,Pi.neg_apply,mul_neg,sum_neg_distrib]

lemma pairing_eq (g : Diagram 1 a) (l r : Row 7) :
    ((pairing l r + pairing r l : ℤ) : ℝ) = ⟪combine a l,combine a r⟫ := by
  rw [pairing,pairing,sum_comm (f := fun i j => lower i j * r i * l j),← sum_add_distrib]
  simp only [combine,sum_inner]
  simp only [Int.cast_sum,inner_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib,Int.cast_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left,real_inner_smul_right,g.gram,← lower_sym]
  push_cast
  ring

end
end PolarHeat.Seven
