/-
Collect all remaining lifts on a simple facet with decay at the scale of the constant mixed term.
-/
import PolarHeat.BisectorQuotient
import PolarHeat.EvenBranch

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Bridge

variable {ι τ : Type} [Fintype ι] {R : ι → Factor V} {weight : ℝ → ℝ}
    {L Q H : Submodule ℤ V} {G : V → ℝ → V → ℝ} {W : τ → V}
    {c x v w z : V}

namespace Bisector
variable {e d A B r m : ℝ} {f g a b : ℝ → ℝ}

variable {J : ℝ → V → ℝ}

def shift (J : ℝ → V → ℝ) (c : V) (t : ℝ) (x : V) := J t (x-c)

def Distant (Q : Submodule ℤ V) (weight : ℝ → ℝ) (J : ℝ → V → ℝ) : Prop :=
  ∀ x c, ∀ u < cost Q c x, Tendsto (fun t => scale weight u t * J t (x-c))
    (𝓝[>] (0:ℝ)) (𝓝 0)

theorem tail (p : SheetExpansion Q R weight (shift J))
    (s : Finset τ) (hd : Distant Q weight J) (h : ∀ i ∈ s, e < cost Q (W i) x)
    (v w : V) :
    let U := fun t y => ∑ i ∈ s, shift J (W i) t y
    Tendsto (fun t => scale weight e t * U t x / t) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    Tendsto (fun t => scale weight e t * second (U t) x v w) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  constructor
  · have ha := tendsto_finsetSum s
      (f := fun i t => scale weight e t * shift J (W i) t x / t)
      (a := fun _ => 0) (fun i hi => suppress (f := fun t => J t (x-W i))
        (h i hi) (hd x (W i)))
    simpa only [Finset.sum_const_zero,Finset.mul_sum,Finset.sum_div] using ha
  have ht := tendsto_finsetSum s
    (f := fun i t => scale weight e t * second (shift J (W i) t) x v w)
    (a := fun _ => 0) (fun i hi => p.far (h i hi) v w)
  rw [Finset.sum_const_zero] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht'
  rw [second_sum_on (f := fun i => shift J (W i) t) (fun i _ => p.smooth _ _ ht'),← mul_sum]

end Bisector
end
end PolarHeat
