/-
Commutation with the complex structure gives a unique pair of real blocks.
-/
import PolarHeat.SevenConstraints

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

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma comm_I {Z : Mat (Double ι)} (h : Commute (complexI ι) Z) :
    ∃ A B : Mat ι, Z = fromBlocks A (-B) B A := by
  obtain ⟨A,B,C,D,e⟩ : ∃ A B C D : Mat ι, Z = fromBlocks A B C D :=
    ⟨_,_,_,_,(fromBlocks_toBlocks Z).symm⟩
  rw [e] at h ⊢
  have t := h.eq
  simp [complexI,im,fromBlocks_multiply,fromBlocks_inj] at t
  exact ⟨A,C,fromBlocks_inj.mpr ⟨rfl,t.1.symm,rfl,t.2.2.1.symm⟩⟩

lemma comm_re {A B C : Mat ι} (h : Commute (fromBlocks A (-B) B A) (re ι C)) :
    Commute A C ∧ Commute B C := by
  have t := h.eq
  simp [re,fromBlocks_multiply,fromBlocks_inj] at t
  exact ⟨t.1,t.2.1⟩

lemma comm_im {A B C : Mat ι} (h : Commute (fromBlocks A (-B) B A) (im ι C)) :
    Commute A C ∧ Commute B C := by
  have t := h.eq
  simp [im,fromBlocks_multiply,fromBlocks_inj] at t
  exact ⟨t.2.1,t.1⟩

end
end PolarHeat.Seven
