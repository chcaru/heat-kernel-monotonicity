/-
An averaged chart tangent to the identity conjugates the smooth germ to its differential.
-/
import PolarHeat.InvolutionDerivative

open Filter
open scoped ContDiff Topology

namespace PolarHeat.Riemann
noncomputable section
namespace IsolatedSymmetry

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {a : E}

def center (f : E → E) (a : E) (x : E) :=
  (1/2:ℝ) • (x + fderiv ℝ f a (f x))

lemma intertwine (h : ContDiffAt ℝ ∞ f a) (ha : f a = a)
    (hi : ∀ᶠ y in 𝓝 a, f (f y) = y) :
    ∀ᶠ y in 𝓝 a, center f a (f y) = fderiv ℝ f a (center f a y) := by
  filter_upwards [hi] with y hy
  rw [center,hy,center,map_smul,map_add,square h ha hi,add_comm]

lemma centered [CompleteSpace E] (h : ContDiffAt ℝ ∞ f a) (ha : f a = a)
    (hi : ∀ᶠ y in 𝓝 a, f (f y) = y) :
    ∃ K : OpenPartialHomeomorph E E, a ∈ K.source ∧ ⇑K = center f a := by
  let D := fderiv ℝ f a
  have hd : HasFDerivAt f D a := (h.differentiableAt (by simp)).hasFDerivAt
  have hc : ContDiffAt ℝ ∞ (center f a) a :=
    contDiffAt_const.smul (contDiffAt_id.add (D.contDiff.contDiffAt.comp a h))
  have ht := ((hasFDerivAt_id a).add (D.hasFDerivAt.comp a hd)).const_smul (1/2:ℝ)
  have hm : HasFDerivAt (center f a) ((ContinuousLinearEquiv.refl ℝ E) : E →L[ℝ] E) a := by
    convert! ht using 1
    ext v
    change v = (1/2:ℝ) • (v + D (D v))
    rw [show D (D v) = v from square h ha hi v]
    module
  exact ⟨hc.toOpenPartialHomeomorph _ hm (by simp),hc.mem_toOpenPartialHomeomorph_source hm _,rfl⟩

end IsolatedSymmetry

end
end PolarHeat.Riemann
