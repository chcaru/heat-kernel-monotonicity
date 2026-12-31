/-
The positive restricted roots have multiplicity two, with all signs accounted for.
-/
import PolarHeat.SevenPeriodDiagram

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

def frequencies (a : Fin 7 → V) (i : Positive) : PDE.Factor V :=
  ⟨axisVec (radius a) (axes a) i.val,2,by norm_num⟩

lemma freq (g : Diagram 1 a) (i : Positive) :
    (frequencies a i).a = (period a)⁻¹ • combine a i.val := scaled_axis g _

lemma positive_mem (a : Fin 7 → V) (i : Positive) : combine a i.val ∈ roots a := by
  rw [roots_eq]
  exact ⟨_,i.property,.inl rfl⟩

lemma frequencies_ne (g : Diagram 1 a) (i : Positive) : (frequencies a i).a ≠ 0 := by
  rw [freq g]
  exact smul_ne_zero (inv_ne_zero (period_pos g).ne') (root_ne g (positive_mem a i))

theorem restricted (g : Diagram 1 a) :
    Exceptional.Restricted (radius a) 2 (axes a) (frequencies a) := by
  have h := scaled_diagram g
  refine ⟨⟨fun i => by change (0:ℝ) < 2; norm_num,fun i j he => ?_⟩,by norm_num,
    fun i => rfl, fun x => ?_⟩
  · exact Subtype.ext ((h.frame checked7 orbits7).unique orbits7 i.property j.property
      (.inl rfl) he)
  constructor
  · rintro ⟨i,rfl|rfl⟩ <;> refine ⟨0,?_⟩ <;> rw [orbits7.support_eq] <;>
      refine ⟨_,i.property,?_⟩
    · left
      exact smul_inv_smul₀ h.pos.ne' _
    right
    rw [smul_neg,frequencies,axisVec,PDE.rescale,smul_inv_smul₀ h.pos.ne']
  rintro ⟨j,hj⟩
  rw [orbits7.support_eq] at hj
  obtain ⟨l,hl,he|he⟩ := hj
  · exact ⟨⟨l,hl⟩,.inl (by rw [frequencies,axisVec,PDE.rescale,← he,inv_smul_smul₀ h.pos.ne'])⟩
  exact ⟨⟨l,hl⟩,.inr (by rw [frequencies,axisVec,PDE.rescale,← smul_neg,← he,inv_smul_smul₀ h.pos.ne'])⟩

end
end PolarHeat.Seven
