/-
Real linearity for regular radial eigenfunctions across the whole flat.
-/
import PolarHeat.OrbitEigenfunctions
import PolarHeat.FreeHeat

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

lemma RadialEigen.zero (R : ι → Factor V) (L : Submodule ℤ V) (e : ℝ) :
    RadialEigen R L e 0 := by
  refine ⟨contDiff_const,fun _ _ _ => rfl,fun _ _ => rfl,fun x _ => ?_⟩
  simp [radialOp,second]

lemma RadialEigen.diff (hf : RadialEigen R L e f) (hg : RadialEigen R L e g) (c : ℝ) :
    RadialEigen R L e (scaledDiff c f g) := by
  refine ⟨hf.smooth.sub (contDiff_const.mul hg.smooth),?_,?_,?_⟩
  · intro x z hz
    rw [scaledDiff,hf.periodic x z hz,hg.periodic x z hz]
    rfl
  · intro k x
    rw [scaledDiff,hf.invariant,hg.invariant]
    rfl
  intro x hx
  rw [radial_sub hf.smooth hg.smooth,hf.equation x hx,hg.equation x hx,scaledDiff]
  ring

lemma RadialEigen.scale (hf : RadialEigen R L e f) (c : ℝ) :
    RadialEigen R L e (c • f) := by
  convert! (RadialEigen.zero R L e).diff hf (-c) using 1
  ext x
  simp [scaledDiff]

lemma RadialEigen.add (hf : RadialEigen R L e f) (hg : RadialEigen R L e g) :
    RadialEigen R L e (f+g) := by
  convert! hf.diff hg (-1) using 1
  ext x
  simp [scaledDiff]

lemma ComplexEigen.scale (hf : ComplexEigen R L e F) (c : ℝ) :
    ComplexEigen R L e (c • F) := by
  simpa [ComplexEigen,Pi.smul_def,Function.comp_def] using And.intro (hf.1.scale c) (hf.2.scale c)

end
end PolarHeat.Harmonic
