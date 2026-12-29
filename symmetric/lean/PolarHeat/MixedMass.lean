/-
Transfer regularity and the mixed Hessian sign from a finite list of linear forms.
-/
import PolarHeat.RootMass
import PolarHeat.Cooperative

open Finset Real Filter
open scoped Topology

namespace PolarHeat.PDE
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]


variable {ι κ : Type} [Fintype ι] [Fintype κ] {R : ι → Factor V} {x a : V} {f : κ → V}

def cosec (u : ℝ) := 1 / sin (π * u) ^ 2

def mixedTest (x p q a : V) := -(⟪a,p⟫ * ⟪a,q⟫) * cosec ⟪a,x⟫

lemma mixed_even (x p q : V) : Function.Even (mixedTest x p q) := by
  intro a
  simp [mixedTest,cosec,inner_neg_left]

open Classical in
def bad (x a : V) : ℝ := if sin (π * ⟪a,x⟫) = 0 then 1 else 0

lemma bad_even (x : V) : Function.Even (bad x) := by
  intro a
  unfold bad
  simp only [inner_neg_left,mul_neg,sin_neg,neg_eq_zero]

lemma bad_zero (hx : 0 < ⟪a,x⟫) (h : ⟪a,x⟫ < 1) : bad x a = 0 := by
  have hp := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hx) (mul_lt_of_lt_one_right pi_pos h)
  exact if_neg hp.ne'

lemma Simple.free (h : Simple R) (he : mass R (bad x) = 0) : Free R x := by
  intro i hi
  have hp : (R i).m * bad x (R i).a ≤ mass R (bad x) := single_le_sum
    (f := fun j => (R j).m * bad x (R j).a)
    (fun j _ => mul_nonneg (R j).nonneg (by unfold bad; split <;> norm_num)) (mem_univ i)
  have h1 : bad x (R i).a = 1 := if_pos hi
  rw [h1,mul_one,he] at hp
  exact (h.positive i).not_ge hp

omit [Fintype κ] in
lemma mixed_mass (hm : ∀ i j, i ≠ j → 0 ≤ mass R (mixedTest x (f i) (f j))) :
    Mixed f R x := by
  intro i j hij
  have he : ∑ a, (R a).weight x * ⟪(R a).a,f i⟫ * ⟪(R a).a,f j⟫ =
      -(π^2) * mass R (mixedTest x (f i) (f j)) := by
    rw [mass,mul_sum]
    exact sum_congr rfl fun _ _ => by unfold Factor.weight Factor.phase mixedTest cosec; ring
  rw [he]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (hm _ _ hij)
end
end PolarHeat.PDE
