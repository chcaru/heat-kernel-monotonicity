/-
The rotation generator depends smoothly on the initial tangent vector, even at zero.
-/
import PolarHeat.SphereMotion
import PolarHeat.ExponentialFlow

open Filter Real Module Submodule
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Round
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {x y : UnitVec E} {a b : Pair E} {r : ℝ}

open MatrixFlow
variable [FiniteDimensional ℝ E]

lemma evolve {A : E →L[ℝ] E} {f : ℝ → E} (hf : ∀ t, HasDerivAt f (A (f t)) t) (t : ℝ) :
    flow A t (f 0) = f t := by
  let g (u : ℝ) := flow A (-u) (f u)
  have hd (z) : HasDerivAt g 0 z := by
    have hl : HasDerivAt (fun u => flow A (-u)) (-(flow A (-z)*A)) z := by
      simpa [Function.comp_def] using (tangent A (-z)).scomp z (hasDerivAt_id' z).neg
    simpa [g,mul_apply_eq_comp] using hl.clm_apply (hf z)
  have he := is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt)
    (fun z => (hd z).deriv) 0 t
  have ht : f 0 = flow A (-t) (f t) := by simpa [g] using he
  rw [ht,← mul_apply_eq_comp,reverse]
  rfl

namespace Frames
variable (s : Frames E F)

def generator (x : UnitVec E) (v : F) : E →L[ℝ] E :=
  (innerSL ℝ x.val).smulRight (s.up x v) - (innerSL ℝ (s.up x v)).smulRight x.val

omit [FiniteDimensional ℝ E] in
lemma generator_apply (x : UnitVec E) (v : F) (z : E) :
    s.generator x v z = ⟪x.val,z⟫ • s.up x v - ⟪s.up x v,z⟫ • x.val := rfl

lemma generator_smooth (x : UnitVec E) : ContDiff ℝ ∞ (s.generator x) := by
  rw [← contDiffOn_univ,contDiffOn_clm_apply]
  intro z
  rw [contDiffOn_univ]
  simp only [s.generator_apply]
  exact (contDiff_const.smul (s.up x).contDiff).sub
    (((s.up x).contDiff.inner ℝ contDiff_const).smul contDiff_const)
end Frames
end
end PolarHeat.Round
