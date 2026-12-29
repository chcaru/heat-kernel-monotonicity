/-
The exceptional Grassmannian. In an arbitrary scaled orthogonal frame the linear term at the foot is exactly parallel to the tested direction.
-/
import PolarHeat.SignedSlope
import PolarHeat.SingularTest

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Face

variable {f : Fin 3 → V} {r : ℝ} {x y z : V} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}


variable (h : Data (n := 2) r 2 0 1 f R L)

include h in
lemma Data.three_mass (g : V → ℝ) (hg : Function.Even g) :
    mass R g =
    2 * (g (rescale r (f 0)) + g (rescale r (f 1)) + g (rescale r (f 2))) +
      (pair g (rescale r (f 0)) (rescale r (f 1)) +
       pair g (rescale r (f 0)) (rescale r (f 2)) +
       pair g (rescale r (f 1)) (rescale r (f 2))) := by
  rw [h.rows g hg]
  simp [Fin.sum_univ_succ]
  rw [pair_swap hg (rescale r (f 0)) (rescale r (f 1)),
    pair_swap hg (rescale r (f 0)) (rescale r (f 2)),
    pair_swap hg (rescale r (f 1)) (rescale r (f 2))]
  ring

def firstTerm (q d y a : V) := -⟪a,d⟫ * ⟪a,y⟫ / ⟪a,q⟫^2

lemma linear_mass (R : ι → Factor V) (q d y : V) :
    linearTerm R q d y = mass R (firstTerm q d y) / 2 := by
  rw [linearTerm,mass,sum_div]
  exact sum_congr rfl fun _ _ => by unfold firstTerm; ring

lemma first_even (q d y : V) : Function.Even (firstTerm q d y) := by
  intro x
  simp only [firstTerm,inner_neg_left,neg_sq]
  ring

include h in
lemma Data.parallel (y : V) :
    linearTerm R (point f 1 2) (direction f 1 2) y =
      (-81/(4*r)) * ⟪y,direction f 1 2⟫ := by
  rw [linear_mass,h.three_mass _ (first_even _ _ _),real_inner_comm (direction f 1 2) y]
  norm_num [firstTerm,pair,direction,point,inner_add_left,inner_sub_left,
    inner_add_right,inner_neg_right,real_inner_smul_right,h.dual,inner_neg_left,
    show (0:Fin 3) ≠ 2 by decide,show (2:Fin 3) ≠ 0 by decide,
    show (1:Fin 3) ≠ 2 by decide,show (2:Fin 3) ≠ 1 by decide]
  simp only [rescale,real_inner_smul_left]
  ring
end
end PolarHeat.ClassicalType
