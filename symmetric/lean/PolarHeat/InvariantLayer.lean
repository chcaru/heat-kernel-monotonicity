/-
Each grouped layer is an invariant eigenfunction, and the layers sum to the heat profile.
-/
import PolarHeat.PolarPolynomialBasis
import PolarHeat.SpectralMinimum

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

open Dynkin Module MeasureTheory
open scoped NNReal

variable [Fintype (group R)] {n : ι → ℕ} {τ : Type} {D : Spectrum V τ}

omit [Fintype (group R)] in
theorem Law.level (h : Law L R D) (t : ℝ) :
    ComplexEigen R L t (fun x => (D.layer t x:ℂ)) := by
  have he : RadialEigen R L t (D.layer t) := by
    refine ⟨by simpa using contDiff_infty.mp (D.layer_smooth t) 2,
      D.layer_periodic h.periodic t,?_,fun x hx => ?_⟩
    · intro k x
      exact group.generate (P := fun U => D.layer t (U x) = D.layer t x) rfl
        (fun i U _ ih => (D.layer_symmetry (h.invariant i) t (U x)).trans ih) k.property
    exact D.layer_equation R x (fun t ht => h.equation t ht x hx) t
  exact ⟨he,.zero ..⟩

omit [Fintype (group R)] in
theorem grouped_profile (D : Spectrum V τ) (ht : 0 < t) (x : V) :
    HasSum (fun s : ℝ => D.layer s x * exp (-s*t)) (D.profile t x) := by
  simp_rw [D.value ht,D.layer_mass]
  exact (D.series x).grouped ht

end
end PolarHeat.Harmonic
