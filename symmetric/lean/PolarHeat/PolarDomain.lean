/-
Classical domain of the negative radial differential operator, defined independently of its spectrum.
-/
import PolarHeat.InvariantCompletion
import PolarHeat.PolarRegularity

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

variable [FiniteDimensional ℝ V] {A B : Functional V}
    {θ : ℝ} {f g : V → ℝ} {F G : V → ℂ}

/-- Classical equation on the regular set, with the test function C² on the whole flat. -/
def ClassicalPart (R : ι → Factor V) (f g : V → ℝ) :=
  ContDiff ℝ 2 f ∧ ∀ x, Free R x → radialOp R f x = -g x

/-- Both functions are continuous, periodic and invariant. The second function is the
continuous extension of minus the polar differential expression applied to the first. -/
structure ClassicalPair (L : Submodule ℤ V) (R : ι → Factor V) (F G : V → ℂ) : Prop where
  first : F ∈ continuousInvariant L R
  second : G ∈ continuousInvariant L R
  re : ClassicalPart R (fun x => (F x).re) (fun x => (G x).re)
  im : ClassicalPart R (fun x => (F x).im) (fun x => (G x).im)

lemma ComplexEigen.classical (h : ComplexEigen R L t F) : ClassicalPair L R F ((t:ℂ) • F) := by
  have hc : F ∈ continuousInvariant L R := ⟨h.cont,h.periods,h.inv⟩
  refine ⟨hc,(continuousInvariant L R).smul_mem _ hc,⟨h.1.smooth,?_⟩,⟨h.2.smooth,?_⟩⟩
  · intro x hx
    simp [h.1.equation x hx]
  intro x hx
  simp [h.2.equation x hx]

lemma ClassicalPart.add {u v : V → ℝ} (h : ClassicalPart R f g) (k : ClassicalPart R u v) :
    ClassicalPart R (f+u) (g+v) := by
  refine ⟨h.1.add k.1,fun x hx => ?_⟩
  have he : f+u = scaledDiff (-1) f u := by ext x;simp [scaledDiff]
  rw [he,radial_sub h.1 k.1,h.2 x hx,k.2 x hx,Pi.add_apply]
  ring

lemma ClassicalPair.add {U W : V → ℂ} (h : ClassicalPair L R F G) (k : ClassicalPair L R U W) :
    ClassicalPair L R (F+U) (G+W) :=
  ⟨Submodule.add_mem _ h.first k.first,Submodule.add_mem _ h.second k.second,
    h.re.add k.re,h.im.add k.im⟩

end
end PolarHeat.Harmonic
