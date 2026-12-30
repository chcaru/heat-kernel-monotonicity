/-
The inverse Cartan matrix pairs fundamental coordinates with coweight coordinates at every metric scale.
-/
import PolarHeat.ExceptionalRecurrence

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

theorem Diagram.mark_gram (g : Diagram r a) (c : Certified T)
    (x : V) (d : Fin n → ℝ) :
    ⟪x,∑ i, d i • weights T a i⟫ =
      ∑ i,∑ j, mark a x i * ((T.M i j:ℝ)/T.δ) * d j := by
  conv_lhs => lhs; rw [(g.frame c.checked c.orbits).dual_expand x]
  simp only [sum_inner,inner_sum,real_inner_smul_right,real_inner_smul_left,weight,rescale,
    g.gram_dual c.checked c.orbits]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  field_simp [g.pos.ne']

theorem Diagram.injective_mark (g : Diagram r a) (t : ESeries n) : Function.Injective (mark a) := by
  intro x y hxy
  have f := g.frame t.certified.checked t.certified.orbits
  calc
    _ = _ := f.dual_expand x
    _ = _ := by rw [hxy]; exact (f.dual_expand y).symm

end
end PolarHeat.Exceptional
