/-
Updating a slot commutes with infinitesimal parallel transport.
-/
import PolarHeat.TupleVariation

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

def shift (g : E → Form E) (x a : E) (t : ℝ) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - t • coefficients g x a

theorem along_update (i : Fin n) (a b : E) (t : ℝ) :
    along g x a (update v i b) t =
      (x + t • a, update (shift g x a t ∘ v) i (shift g x a t b)) := by
  rw [along_eq]
  refine Prod.ext rfl ?_
  funext j
  change update v i b j - t • coefficients g x a (update v i b j) =
    update (shift g x a t ∘ v) i (shift g x a t b) j
  rw [update_apply,update_apply]
  split <;> rfl

theorem along_slots (a : E) (T : Args E n → ℝ) (h : ∀ᶠ y in 𝓝 x, Slots (fun w => T (y,w)))
    (i : Fin n) (b c : E) (r : ℝ) :
    T ∘ along g x a (update v i (b + r • c)) =ᶠ[𝓝 (0:ℝ)]
      fun t => T (along g x a (update v i b) t) + r * T (along g x a (update v i c) t) := by
  have hc : Tendsto (fun t : ℝ => x + t • a) (𝓝 0) (𝓝 x) := by
    have hd : Continuous (fun t : ℝ => x + t • a) := by fun_prop
    simpa using hd.tendsto 0
  filter_upwards [hc.eventually h] with t ht
  rw [comp_apply,along_update,along_update,along_update,map_add,map_smul]
  exact ht _ i _ _ _

end Geometry.Tensor
end
end PolarHeat
