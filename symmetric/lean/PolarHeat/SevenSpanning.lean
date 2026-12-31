/-
The signed generators exhaust the algebra, including all toral directions.
-/
import PolarHeat.SevenModes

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

lemma full (g : Diagram 1 a) (T : Submodule ℝ (alg a))
    (ht : ∀ x, flat g x ∈ T) (hp : ∀ i b, pair a i b ∈ T) : T = ⊤ := by
  let U := T.map (alg a).subtype
  have hu : alg a ≤ U := by
    apply Submodule.span_le.mpr
    intro A h
    cases h with
    | torus t =>
      refine ⟨_,ht (scale a • t),?_⟩
      change (flat g _).val = H a t
      rw [flat_val,inv_smul_smul₀ (scale_pos g).ne']
    | first x hx =>
      rw [roots_eq] at hx
      rcases hx with ⟨l,hl,rfl|rfl⟩
      · exact ⟨_,hp ⟨l,hl⟩ true,rfl⟩
      rw [P_neg]
      exact ⟨_,hp ⟨l,hl⟩ true,rfl⟩
    | second x hx =>
      rw [roots_eq] at hx
      rcases hx with ⟨l,hl,rfl|rfl⟩
      · exact ⟨_,hp ⟨l,hl⟩ false,rfl⟩
      rw [Q_neg]
      exact U.neg_mem ⟨_,hp ⟨l,hl⟩ false,rfl⟩
  apply top_unique
  intro v _
  obtain ⟨w,hw,e⟩ := hu v.property
  exact (Subtype.ext e : w = v) ▸ hw

theorem planes (g : Diagram 1 a) :
    Subrotation.Planes (flat g) (frequencies a) (pair a) :=
  ⟨alg_skew g,(restricted g).simple,frequencies_ne g,fun _ => rfl,
    fun _ _ => H_commute _ _ _,pair_frame g,pair_modes g,full g⟩

end
end PolarHeat.Seven
