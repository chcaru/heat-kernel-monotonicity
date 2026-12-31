/-
The seven simple frequencies lie in the same nonorthogonality component.
-/
import PolarHeat.SevenFrequencies
import PolarHeat.ConnectedBlock

open Finset Real Filter
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Seven
noncomputable section

open Exceptional
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a : Fin 7 → V} {x y z u v : V} {i j : Fin 7}

open Matrix RotationGroup
open scoped Matrix.Norms.Frobenius Classical
attribute [local instance] RotationGroup.euclidean

open Deck

def simpleIndex (i : Fin 7) : Positive := ⟨vertex i,orbits7.simple i⟩

lemma simple_freq (g : Diagram 1 a) (i) :
    (frequencies a (simpleIndex i)).a = (period a)⁻¹ • a i := by
  rw [freq g]
  exact congrArg ((period a)⁻¹ • ·) (vertex_value a i)

lemma bond_link (g : Diagram 1 a) (i j : Fin 7) (h : cartan i j ≠ 0) :
    linked (frequencies a) (simpleIndex i) (simpleIndex j) := by
  by_contra hn
  have e := Deck.orthogonal hn
  rw [simple_freq g,simple_freq g,real_inner_smul_left,real_inner_smul_right,
    g.gram,one_mul] at e
  have hp := inv_ne_zero (period_pos g).ne'
  exact (mul_ne_zero hp (mul_ne_zero hp (by exact_mod_cast h))) e

lemma simple_link (g : Diagram 1 a) (i) :
    linked (frequencies a) (simpleIndex i) (simpleIndex 3) := by
  have h := bond_link g 2 3 (by decide)
  have k := bond_link g 4 3 (by decide)
  have u := (bond_link g 5 4 (by decide)).join k
  fin_cases i
  · exact (bond_link g 0 2 (by decide)).join h
  · exact bond_link g 1 3 (by decide)
  · exact h
  · exact linked.refl _ _
  · exact k
  · exact u
  exact (bond_link g 6 5 (by decide)).join u

end
end PolarHeat.Seven
