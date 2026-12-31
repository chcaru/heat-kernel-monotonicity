/-
The two possible intermediate weights of a two-root string and the condition on the endpoint.
-/
import PolarHeat.SevenCompositions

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

lemma node_balance (g : Diagram 1 a) (hx : x ∈ roots a) (hy : y ∈ roots a)
    (j : Node a) (h : j.val+(x+y) ∈ nodes a) :
    ⟪x,j.val⟫ + ⟪y,j.val⟫ + ⟪x,y⟫ = -2 := by
  have e := node_size g h
  rw [norm_add_sq_real,node_size g j.property,norm_add_sq_real,root_size g hx,root_size g hy,
    real_inner_comm (x+y),inner_add_left] at e
  linarith

lemma string_options (g : Diagram 1 a) (hx : x ∈ roots a) (hy : y ∈ roots a)
    (j : Node a) (h : j.val+(x+y) ∈ nodes a) :
    (⟪x,y⟫ = -1 → (j.val+x ∈ nodes a ↔ j.val+y ∉ nodes a)) ∧
    (⟪x,y⟫ = 0 → j.val+x ∈ nodes a ∧ j.val+y ∈ nodes a) ∧ ⟪x,y⟫ ≠ 1 := by
  have e := node_balance g hx hy j h
  rw [node_add g hx j.property,node_add g hy j.property]
  rw [show ⟪x,y⟫ = -2 - ⟪x,j.val⟫ - ⟪y,j.val⟫ by linarith]
  rcases minuscule g hx j.property with u|u|u <;>
    rcases minuscule g hy j.property with v|v|v <;> rw [u,v] <;> norm_num

end
end PolarHeat.Seven
