/-
Exact piecewise-linear partial sums on three blocks of arbitrary allowed size.
-/
import PolarHeat.HighDegreeSizes

open Finset Real Filter
open scoped Topology

namespace PolarHeat.TypeA
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

namespace Blocks

variable {n d k l : ℕ} {e : Fin n → V} {r m : ℝ} {x y z : V} {i j : Fin n}
    {L : Submodule ℤ V} {ι : Type} [Fintype ι] {R : ι → Factor V}

def first (n l : ℕ) := (univ : Finset (Fin n)).filter fun i => i.val < l

@[simp] lemma mem_first : i ∈ first n l ↔ i.val < l := by simp [first]

lemma before (i : Fin n) : first n i.val = Iio i := by ext; simp

lemma full : first n n = univ := by ext; simp

lemma size (hl : l ≤ n) : (first n l).card = l := by
  rcases hl.eq_or_lt with rfl|hu
  · simp [full]
  · rw [show first n l = Iio (⟨l,hu⟩ : Fin n) from before ⟨l,hu⟩,Fin.card_Iio]

lemma cut (a : ℕ) (hl : l ≤ n) (x : ℝ) :
    ∑ i ∈ first n l, (if i.val < a then x else 0) = (min l a:ℕ) * x := by
  have he : (first n l).filter (fun i => i.val < a) = first n (min l a) := by
    ext; simp
  rw [← sum_filter,he,sum_const,nsmul_eq_mul,size ((min_le_left _ _).trans hl)]

def values (d k : ℕ) (i : Fin n) :=
  (if i.val < k then p d else 0) + (if i.val < 2*k then b d else 0) - p d

def top (d k l : ℕ) := (min l k:ℕ) * p d + (min l (2*k):ℕ) * b d - l * p d

lemma partial_sum (hl : l ≤ n) :
    ∑ i ∈ first n l, values d k i = top d k l := by
  simp only [values,sum_sub_distrib,sum_add_distrib,cut _ hl,sum_const,nsmul_eq_mul,
    size hl,top]

end Blocks
end
end PolarHeat.TypeA
