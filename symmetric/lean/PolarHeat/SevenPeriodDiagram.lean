/-
The scaled simple roots and weight coordinates in metric units.
-/
import PolarHeat.SevenIsometry
import PolarHeat.PositiveRepresentatives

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

def axes (a : Fin 7 → V) (i) := period a • a i
def radius (a : Fin 7 → V) := period a ^ 2

lemma scaled_diagram (g : Diagram 1 a) : Diagram (radius a) (axes a) := by
  have hp := period_pos g
  refine ⟨pow_pos hp _,?_,fun i j => ?_⟩
  · apply top_unique
    rw [← g.span]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have h := (space (axes a)).smul_mem (period a)⁻¹ (space_mem _ i)
    rwa [axes,inv_smul_smul₀ hp.ne'] at h
  rw [axes,axes,real_inner_smul_left,real_inner_smul_right,g.gram,radius]
  ring

lemma scaled_combine (a : Fin 7 → V) (l : Row 7) :
    combine (axes a) l = period a • combine a l := by
  simp only [combine,axes,Finset.smul_sum]
  exact sum_congr rfl (fun i _ => smul_comm _ _ _)

lemma scaled_base (a : Fin 7 → V) : base (axes a) = period a • base a := by
  rw [base,base,weights,weights,scaled_combine,smul_comm]

lemma scaled_axis (g : Diagram 1 a) (l : Row 7) :
    axisVec (radius a) (axes a) l = (period a)⁻¹ • combine a l := by
  rw [axisVec,PDE.rescale,scaled_combine,smul_smul,radius]
  have hp := period_pos g
  congr 1
  field_simp

end
end PolarHeat.Seven
