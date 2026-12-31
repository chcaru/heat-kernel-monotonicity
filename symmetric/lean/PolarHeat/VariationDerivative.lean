/-
The horizontal derivative is the derivative along the first-order parallel variation.
-/
import PolarHeat.VariationUpdate

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section
namespace Geometry.Tensor

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {φ : E → F} {x : E} {g : E → Form E} {h : F → Form F}

variable {n : ℕ} {u : E → ℝ} {v : Fin n → E}

open Function

variable [FiniteDimensional ℝ E]

theorem vary {T : Args E n → ℝ} (h : DifferentiableAt ℝ T (x,v)) (a : E) :
    HasDerivAt (T ∘ along g x a v) (fderiv ℝ T (x,v) (drift g x a v)) 0 := by
  have hd : HasDerivAt (along g x a v) (drift g x a v) 0 := by
    simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const
      (drift g x a v)).const_add (x,v))
  have he : along g x a v 0 = (x,v) := by simp [along]
  have ht : DifferentiableAt ℝ T (along g x a v 0) := he.symm ▸ h
  simpa only [he] using ht.hasFDerivAt.comp_hasDerivAt 0 hd

theorem slots_variation {T : Args E n → ℝ}
    (hd : ∀ w, DifferentiableAt ℝ T (x,w))
    (h : ∀ᶠ y in 𝓝 x, Slots (fun w => T (y,w))) (a : E) :
    Slots (fun w => fderiv ℝ T (x,w) (drift g x a w)) := by
  intro v i b c r
  have H (z) := vary (g:=g) (hd (update v i z)) a
  exact (H _).unique (((H b).add ((H c).const_mul r)).congr_of_eventuallyEq
    (along_slots (g:=g) (v:=v) a T h i b c r))

end Geometry.Tensor
end
end PolarHeat
