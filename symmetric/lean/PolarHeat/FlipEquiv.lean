/-
Point symmetries as isometries. Naturality and reversal of
entire flats follow from short-segment data.
-/
import PolarHeat.SymmetryLift

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {X : Type} [MetricSpace X] {S : Symmetries X}
    {L : Submodule ℤ V} {M : LocalFlats X L} {a : X} {f : V → X}


namespace Symmetries

def reflection (S : Symmetries X) (h : Joined X) (x : X) : X ≃ᵢ X where
  toFun := S.flip x
  invFun := S.flip x
  left_inv := S.involution h x
  right_inv := S.involution h x
  isometry_toFun := S.isometry x

@[simp] theorem refl_inv (h : Joined X) (x : X) :
    (S.reflection h x)⁻¹ = S.reflection h x := rfl

theorem equivariant (h : Joined X) (e : X ≃ᵢ X) (x y : X) :
    e (S.flip x y) = S.flip (e x) (e y) := by
  have hc : Covering e :=
    ⟨e.surjective,h,h,1,one_pos,fun a b _ => e.dist_eq a b,
      fun a b hb => ⟨e.symm b,e.apply_symm_apply _,by
        rwa [← e.dist_eq,e.apply_symm_apply]⟩⟩
  exact hc.respects S S x y

theorem conj (S : Symmetries X) (h : Joined X) (e : X ≃ᵢ X) (x : X) :
    e * S.reflection h x * e⁻¹ = S.reflection h (e x) := by
  apply IsometryEquiv.ext
  intro y
  change e (S.flip x (e⁻¹ y)) = S.flip (e x) y
  rw [S.equivariant h,e.apply_inv_self]

end Symmetries

theorem normed_joined : Joined V := by
  intro a b
  refine ⟨fun t : ℝ => a + t • (b-a),?_,by simp,by simp⟩
  intro t _ u _
  simp only [dist_add_left,zero_smul,one_smul,dist_zero_left]
  rw [dist_eq_norm,← sub_smul,norm_smul,Real.norm_eq_abs]


omit [InnerProductSpace ℝ V] in
lemma LocalFlats.localMetric (hf : f ∈ M.charts a) : LocalMetric f M.r := by
  intro x y
  rw [dist_eq_norm]
  exact M.small _ _ hf _ _

theorem LocalFlats.reflected (hf : f ∈ M.charts a) (S : Symmetries X) (x y : V) :
    S.flip (f x) (f y) = f (x+x-y) := by
  let d := min S.r M.r / 2
  have hd : 0 < d := half_pos (lt_min S.positive M.positive)
  have hs : 2*d ≤ S.r := by unfold d;linarith [min_le_left S.r M.r]
  have hm : 2*d ≤ M.r := by unfold d;linarith [min_le_right S.r M.r]
  have E : S.flip (f x) ∘ f = f ∘ (fun z => x+x-z) := by
    apply LocalMetric.unique normed_joined hd (S.unique.shrink (by linarith)) _ _ x
    · intro z hz
      have he : dist x (x+x-z) = dist x z := by
        rw [dist_eq_norm,dist_eq_norm,show x - (x+x-z) = -(x-z) by abel,norm_neg]
      have hu : dist z (x+x-z) = 2*dist x z := by
        rw [dist_eq_norm,dist_eq_norm,show z - (x+x-z) = -(2:ℝ) • (x-z) by module,
          norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos two_pos]
      dsimp only [Function.comp_apply]
      apply S.reverse
      · rw [localMetric hf _ _ (by linarith)];linarith
      · rw [localMetric hf _ _ (by linarith),localMetric hf _ _ (by linarith),he]
      rw [localMetric hf _ _ (by linarith),localMetric hf _ _ (by linarith),hu]
    · intro b c hb
      rw [Function.comp_apply,Function.comp_apply,(S.isometry _).dist_eq]
      exact localMetric hf b c (by linarith)
    intro b c hb
    simp only [Function.comp_apply]
    have e : dist (x+x-b) (x+x-c) = dist b c := by
      rw [dist_eq_norm,dist_eq_norm,show (x+x-b)-(x+x-c) = -(b-c) by abel,norm_neg]
    rw [localMetric hf _ _ (by linarith),e]
  exact congrFun E y
end
end PolarHeat
