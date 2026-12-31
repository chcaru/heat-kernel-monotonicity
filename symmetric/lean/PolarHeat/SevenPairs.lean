/-
The two real root generators are orthogonal and rotate at the required frequency.
-/
import PolarHeat.SevenFrequencies
import PolarHeat.SubrotationPeriods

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

def pair (a : Fin 7 → V) (i : Positive) : Bool → alg a
  | true => ⟨P a (combine a i.val),P_mem (positive_mem a i)⟩
  | false => ⟨Q a (combine a i.val),Q_mem (positive_mem a i)⟩

lemma pair_frame (g : Diagram 1 a) (i : Positive) : PolarHeat.Frame (pair a i) := by
  have h := generators_ne g (positive_mem a i)
  have e := generators_orthogonal g (positive_mem a i)
  constructor
  · rintro (_|_)
    · exact pow_pos (norm_pos_iff.mpr h.2) _
    exact pow_pos (norm_pos_iff.mpr h.1) _
  rintro (_|_) (_|_) h
  · contradiction
  · rw [real_inner_comm]
    exact e
  · exact e
  contradiction

lemma angle (g : Diagram 1 a) (i : Positive) (y : V) :
    ⟪combine a i.val,(scale a)⁻¹ • y⟫ = 2*Real.pi*⟪(frequencies a i).a,y⟫ := by
  rw [freq g,real_inner_smul_right,real_inner_smul_left,period]
  have hs := scale_pos g
  have hp := Real.pi_pos
  field_simp

end
end PolarHeat.Seven
