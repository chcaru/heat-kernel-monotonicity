/-
A finite derivative can be computed by binning the orbit dot products.
-/
import PolarHeat.ExceptionalFold

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Exceptional
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {a w : Fin n → V} {r m : ℝ} {x y z q d : V}
    {Q L : Submodule ℤ V} {i j k : Fin n} {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {e : Position n} {l : Row n} {B : List (Row n)}

variable {T : Table n} {u : Row n}

open Harmonic

open scoped Classical

omit [Fintype ι] in
theorem grouped [Finite (group R)] (v q d : V) :
    let B := orbitSet R v
    let f := fun y => folded ⟪y,q⟫
    test R v q d =
      ∑ p ∈ (B.image f) with 0 < p ∧ p < 1/2, sine p *
        ∑ y ∈ B with f y = p,polarity ⟪y,q⟫ * ⟪y,d⟫ := by
  intro B f
  rw [test,← sum_fiberwise_of_maps_to (s := B) (t := B.image f) (g := f)
    (fun y h => mem_image_of_mem _ h)]
  rw [sum_filter]
  refine sum_congr rfl fun p _ => ?_
  split
  · rw [mul_sum]
    refine sum_congr rfl fun y hy => ?_
    rw [← (mem_filter.mp hy).2,← mul_assoc]
    exact congrArg (· * ⟪y,d⟫) (fold ⟪y,q⟫)
  rename_i hn
  refine sum_eq_zero fun y hy => ?_
  change sine ⟪y,q⟫ * ⟪y,d⟫ = 0
  rw [fold,omit_bin _ (by change ¬(0 < f y ∧ f y < 1/2); rwa [(mem_filter.mp hy).2]),
    zero_mul,zero_mul]

end
end PolarHeat.Exceptional
