/-
Triviality of the skew centralizer inside the two linear constraints.
-/
import PolarHeat.TwistedScalars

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

theorem centralizer (g : Diagram 1 a) {Z : M a} (ht : Zᵀ = -Z)
    (hi : Commute (complexI (Node a)) Z) (hj : Commute (anti (twist a)) Z)
    (h : ∀ A ∈ alg a, Commute Z A) : Z = 0 := by
  haveI : Nonempty (Node a) := ⟨_,base_mem a⟩
  obtain ⟨A,B,rfl⟩ := comm_I hi
  have t (v) := comm_im (h _ (H_mem a v))
  have u (x) (hx : x ∈ roots a) := comm_re (h _ (P_mem hx))
  obtain ⟨r,rfl⟩ := scalar g (A := A) (fun v => (t v).1) (fun x hx => (u x hx).1)
  obtain ⟨s,rfl⟩ := scalar g (A := B) (fun v => (t v).2) (fun x hx => (u x hx).2)
  have hr := scalar_skew ht
  have hs := scalar_twist (twist_ne g) hj
  subst r s
  ext (i|i) (j|j) <;> simp

end
end PolarHeat.Seven
