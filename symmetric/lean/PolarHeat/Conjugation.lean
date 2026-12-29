/-
Identify the zero-derivative observable at a singular foot, without any asymptotic expansion there.
-/
import PolarHeat.HalfDensity

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Face
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {X : Type} [TopologicalSpace X]

open PDE
open scoped ContDiff

variable {ι : Type} [Fintype ι] {R : ι → Factor V} {P : Patch V X}
    {q d y x : V} {G : ℝ → V → ℝ} {ε : ℝ}


structure Conjugation (P : Patch V X) (R : ι → Factor V) (G : ℝ → V → ℝ)
    (h : V → ℝ) : Prop where
  tangent : Tangent R P.q P.d
  smooth : ContDiff ℝ ∞ h
  local_form : ∀ᶠ x in 𝓝 P.q, 0 < h x ∧
    (∀ᶠ s in 𝓝 (0:ℝ), log (h (x+s • P.d)) - log (h x) =
      logDensity R (x+s • P.d) - logDensity R x) ∧
    ∀ w, P.q + P.y w = x → ∀ r > (0:ℝ),
      P.Y r w = h x * G r x ∧ ∀ v,
      ⟪v,P.grad r w⟫ = D v h x * G r x + h x * D v (G r) x

namespace Conjugation

variable {h : V → ℝ}

lemma slope (c : Conjugation P R G h) :
    ∀ᶠ x in 𝓝 P.q, D P.d h x = jac R x P.d * h x := by
  filter_upwards [c.local_form,c.tangent.near] with x hx ht
  have hl := ((at_zero c.smooth x P.d).log (by simpa using hx.1.ne')).sub_const (log (h x))
  have hr := (ht.deriv.sub_const (logDensity R x)).congr_of_eventuallyEq hx.2.1
  have he := hl.unique hr
  simp only [zero_smul,add_zero] at he
  exact (div_eq_iff hx.1.ne').mp he

lemma observable (c : Conjugation P R G h) :
    P.Observable (jac R P.q P.d) (fun t => fderiv ℝ (G t) P.q P.d) := by
  filter_upwards [self_mem_nhdsWithin] with t ht hz
  obtain ⟨hy,hg⟩ := c.local_form.self_of_nhds.2.2 P.base (by rw [P.zero,add_zero]) t ht
  rw [hy,hg,c.slope.self_of_nhds,show D P.d (G t) P.q = 0 from hz]
  ring

end Conjugation
end
end PolarHeat.Face
