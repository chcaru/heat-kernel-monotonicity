/-
The full invariant complex eigenspace is a linear subspace of functions on the flat.
-/
import PolarHeat.RadialLinearity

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

lemma ComplexEigen.zero (R : ι → Factor V) (L : Submodule ℤ V) (t : ℝ) :
    ComplexEigen R L t 0 := ⟨.zero ..,.zero ..⟩

lemma ComplexEigen.add (hf : ComplexEigen R L t F) (hg : ComplexEigen R L t G) :
    ComplexEigen R L t (F+G) :=
  ⟨hf.1.add hg.1,hf.2.add hg.2⟩

lemma ComplexEigen.smul (hf : ComplexEigen R L t F) (z : ℂ) :
    ComplexEigen R L t (z • F) := by
  refine ⟨?_,?_⟩
  · convert! (hf.1.scale z.re).diff hf.2 z.im using 1
  convert! (hf.1.scale z.im).add (hf.2.scale z.re) using 1
  ext x
  simp [Complex.mul_im,add_comm]

def eigenspace (R : ι → Factor V) (L : Submodule ℤ V) (e : ℝ) :
    Submodule ℂ (V → ℂ) where
  carrier := {F | ComplexEigen R L e F}
  zero_mem' := ComplexEigen.zero ..
  add_mem' := fun h k => ComplexEigen.add h k
  smul_mem' := fun c _ h => ComplexEigen.smul h c

lemma eigenspace_mem : F ∈ eigenspace R L e ↔ ComplexEigen R L e F := Iff.rfl

end
end PolarHeat.Harmonic
