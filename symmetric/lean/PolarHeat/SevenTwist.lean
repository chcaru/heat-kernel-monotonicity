/-
The signs of the antilinear operator reversing a weight. Their ratio along an edge is the pairing with twice the highest weight.
-/
import PolarHeat.SevenClosedBracket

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

def phase (a : Fin 7 → V) (x : V) := eps a (x-base a) (base a + base a)

def flip (g : Diagram 1 a) (i : Node a) : Node a := ⟨-i.val,node_neg g i.property⟩

def twist (a : Fin 7 → V) : Mat (Node a) := Matrix.of fun i j =>
  if i.val = -j.val then phase a j.val else 0

lemma twist_ne (g : Diagram 1 a) : twist a ≠ 0 := by
  intro e
  let i : Node a := ⟨base a,base_mem _⟩
  have h := congrArg (fun A => A (flip g i) i) e
  exact eps_ne a (i.val-base a) (base a + base a) (by simpa [twist,flip,phase] using h)

lemma phase_move (g : Diagram 1 a) (hx : x ∈ roots a) (hy : y ∈ nodes a) :
    phase a (y+x) = phase a y * eps a x (base a + base a) := by
  rw [phase,phase,add_sub_right_comm,eps_add_left g (node_diff g hy) (root_lattice hx)]

lemma endpoint_sign (g : Diagram 1 a) (hx : x ∈ roots a) (hy : y ∈ nodes a) :
    eps a (-x) (-y-base a) = eps a x (y-base a) * eps a x (base a + base a) := by
  rw [eps_neg_left g (root_lattice hx),show -y-base a = -((y-base a)+(base a+base a)) by abel,
    eps_neg_right g ((lattice a).add_mem (node_diff g hy) (twice_base a)),
    eps_add_right g (node_diff g hy) (twice_base a)]

end
end PolarHeat.Seven
