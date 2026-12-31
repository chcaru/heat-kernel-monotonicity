/-
Exact center in the irreducible weight representation.
-/
import PolarHeat.SevenCentralRotations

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

variable {K : Subgroup (SO (Index a))}

theorem center (g : Diagram 1 a) (r : Realizes (alg a) K) (z : K) :
    z ∈ Subgroup.center K ↔ z.val.val = 1 ∨ z.val.val = -1 := by
  constructor
  · intro hz
    have h := constrained g
    have k := r.generates _ (fun v => h.exp_mem
      (u := ⟨v.val,r.skewed v.property⟩) v.property)
    obtain ⟨hi,hj,-⟩ := k z.property
    obtain ⟨c,hc⟩ := scalar_matrix g hi hj (r.central z hz)
    exact scalar_sign c hc
  intro he
  rw [Subgroup.mem_center_iff]
  intro w
  apply Subtype.ext
  apply Subtype.ext
  change w.val.val * z.val.val = z.val.val * w.val.val
  rcases he with h|h <;> simp [h]

end
end PolarHeat.Seven
