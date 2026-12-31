/-
The linearization of a smooth involution at a fixed point is again an involution.
-/
import PolarHeat.SmoothInverse

open Filter
open scoped ContDiff Topology

namespace PolarHeat.Riemann
noncomputable section
namespace IsolatedSymmetry

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {a : E}

lemma square (h : ContDiffAt ℝ ∞ f a) (ha : f a = a)
    (hi : ∀ᶠ y in 𝓝 a, f (f y) = y) : Function.Involutive (fderiv ℝ f a) := by
  have hd := h.differentiableAt (by simp)
  have he : f ∘ f =ᶠ[𝓝 a] id := hi
  have hm := he.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp a (by rw [ha]; exact hd) hd,ha,fderiv_id] at hm
  exact fun v => DFunLike.congr_fun hm v

end IsolatedSymmetry

end
end PolarHeat.Riemann
