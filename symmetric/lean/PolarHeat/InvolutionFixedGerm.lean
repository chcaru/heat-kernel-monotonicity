/-
An isolated fixed point of a smooth involution is exactly a point with differential minus the identity.
-/
import PolarHeat.IsolatedFixedVector

open Filter
open scoped ContDiff Topology

namespace PolarHeat.Riemann
noncomputable section
namespace IsolatedSymmetry

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {a : E}

lemma negative [CompleteSpace E] (h : ContDiffAt ℝ ∞ f a) (ha : f a = a)
    (hi : ∀ᶠ y in 𝓝 a, f (f y) = y) :
    (∀ᶠ y in 𝓝 a, f y = y → y = a) ↔ ∀ v, fderiv ℝ f a v = -v := by
  constructor
  · intro hs v
    apply eq_neg_of_add_eq_zero_left
    apply trivial h ha hi hs
    rw [map_add,square h ha hi,add_comm]
  intro hd
  obtain ⟨K,hk,he⟩ := centered h ha hi
  filter_upwards [K.open_source.mem_nhds hk] with y hy hfy
  apply K.injOn hy hk
  simp only [he,center,hfy,ha,hd,add_neg_cancel]

end IsolatedSymmetry

end
end PolarHeat.Riemann
