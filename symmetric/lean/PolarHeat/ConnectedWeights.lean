/-
Propagation along the connected weight orbit reduces the joint real commutant to scalars.
-/
import PolarHeat.SevenCommutingScalars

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

lemma constant_diag (g : Diagram 1 a) (d : Node a → ℝ)
    (h : ∀ x ∈ roots a, Commute (Matrix.diagonal d) (jump a x + jump a (-x))) :
    ∀ i, d i = d ⟨base a,base_mem a⟩ := by
  let P := fun x : V => ∀ hx : x ∈ nodes a, d ⟨x,hx⟩ = d ⟨base a,base_mem a⟩
  suffices ∀ x ∈ nodes a, P x from fun i => this _ i.property i.property
  intro x hx
  refine node_induction g (P := P) (fun _ => rfl) ?_ hx
  intro y hy he j hu
  refine Eq.trans ?_ (he hy)
  have r := root_simple a j
  rcases minuscule g r hy with e|e|e
  · apply along_edge h g r
    simp [reflection,e]
  · congr 1
    exact Subtype.ext (by simp [reflection,e])
  apply along_edge h g (root_neg r)
  simp [reflection,e,sub_eq_add_neg]

lemma scalar (g : Diagram 1 a) {A : Mat (Node a)}
    (h : ∀ v, Commute A (diagOp a v)) (f : ∀ x ∈ roots a, Commute A (jump a x + jump a (-x))) :
    ∃ t : ℝ, A = t • (1 : Mat (Node a)) := by
  rw [comm_diagonal h] at f ⊢
  refine ⟨A ⟨_,base_mem a⟩ ⟨_,base_mem a⟩,?_⟩
  ext i j
  by_cases e : i = j
  · subst j
    simpa using constant_diag g _ f i
  simp [e]

end
end PolarHeat.Seven
