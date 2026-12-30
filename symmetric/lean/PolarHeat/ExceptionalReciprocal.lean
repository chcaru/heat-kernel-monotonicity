/-
Recover the unscaled directional sum from the integer height bins.
-/
import PolarHeat.ExceptionalRationalPart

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

theorem Certified.rational_value (c : Certified T) (d : Diagram r a) (h : Restricted r m a R) :
    let w := weights T a
    let q := T.e.point w
    ∑ i ∈ Stratum.varying R q, ⟪(R i).a,chord T w⟫ / ⟪(R i).a,q⟫ = rationalRoots T := by
  intro w q
  have hf := d.frame c.checked c.orbits
  apply mul_left_cancel₀ h.positive.ne'
  rw [← ratio_sum _ _ h,d.rows h c.checked c.orbits _ (ratio_even _ _)]
  congr 1
  rw [rationalRoots,evaluate_collect,c.checked.chord_eq]
  unfold q w
  induction T.roots with
  | nil => simp
  | cons l t ih =>
    simp only [List.map_cons,List.sum_cons,mul_add,ih]
    rw [ratio,hf.eval_height,real_inner_smul_right,hf.eval_change]
    ring

end
end PolarHeat.Exceptional
