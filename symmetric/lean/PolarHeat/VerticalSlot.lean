/-
A single vertical direction differentiates the corresponding argument.
-/
import PolarHeat.LinearTensorSlots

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

variable {T : Args E n → ℝ}

theorem vertical_slot (hd : DifferentiableAt ℝ T (x,v)) (h : Slots (fun w => T (x,w)))
    (i : Fin n) (b : E) :
    fderiv ℝ T (x,v) (0,Pi.single i b) = T (x,update v i b) := by
  let ξ : Args E n := (0,Pi.single i b)
  let p := fun r : ℝ => (x,v) + r • ξ
  have hp : HasDerivAt p ξ 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const ξ).const_add (x,v)
  have he : p 0 = (x,v) := by simp [p]
  have hf : DifferentiableAt ℝ T (p 0) := he.symm ▸ hd
  have hs := hf.hasFDerivAt.comp_hasDerivAt 0 hp
  rw [he] at hs
  have eq : T ∘ p = fun r : ℝ => T (x,v) + r * T (x,update v i b) := by
    funext r
    have ha : p r = (x,update v i (v i + r • b)) := by
      refine Prod.ext (by change x + r • (0:E) = x; simp) ?_
      funext j
      change v j + r • Pi.single (M:=fun _ => E) i b j = update v i _ j
      by_cases hij : j = i <;> simp [hij]
    rw [comp_apply,ha]
    simpa using h v i (v i) b r
  rw [eq] at hs
  simpa using hs.unique (((hasDerivAt_id' (0:ℝ)).mul_const (T (x,update v i b))).const_add (T (x,v)))

end Geometry.Tensor
end
end PolarHeat
