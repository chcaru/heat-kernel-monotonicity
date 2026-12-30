/-
Convert the integer orbit calculation to the derivative in the actual vertex-difference direction.
-/
import PolarHeat.ExceptionalVertices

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

def edgeValue (T : Table n) :=
  ((T.e.c:ℝ)*T.e.b)⁻¹ * ((T.δ:ℝ)⁻¹ * lateSum T.e T.waves T.δ)

theorem edgeValue_ne (c : Certified T) : edgeValue T ≠ 0 :=
  mul_ne_zero (inv_ne_zero (mul_ne_zero (by exact_mod_cast c.checked.edge.cpos.ne')
    (by exact_mod_cast c.checked.edge.bpos.ne')))
    (mul_ne_zero (inv_ne_zero (by exact_mod_cast c.checked.δpos.ne')) c.long)

omit [Fintype ι] in
theorem test_scale [Finite (group R)] (v q d : V) (a : ℝ) :
    test R v q (a • d) = a * test R v q d := by
  rw [test,test,mul_sum]
  exact sum_congr rfl fun _ _ => by rw [real_inner_smul_right];ring

theorem Diagram.edge_value [Finite (group R)] (g : Diagram r a)
    (h : Restricted r m a R) (t : ESeries n) :
    test R (fundamental t.table r a t.table.first) (t.table.e.point (weights t.table a))
      (chord t.table (weights t.table a)) = edgeValue t.table := by
  classical
  have p := g.setup h t
  rw [t.certified.checked.chord_eq,test_scale,test,g.first_set h,List.sum_toFinset _ p.nodup]
  exact congrArg (_ * ·) (p.base.long_sum _ _ _)

end
end PolarHeat.Exceptional
