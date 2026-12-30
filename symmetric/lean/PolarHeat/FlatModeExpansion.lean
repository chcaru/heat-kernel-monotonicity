/-
The normalized Fourier expansion on every intrinsic flat torus, with both endpoints.
-/
import PolarHeat.FlatIntrinsic
import PolarHeat.FlatRay
import PolarHeat.Canonical

open Finset Real Filter
open scoped Topology

namespace PolarHeat.TypeA
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {L : Submodule ℤ V}
open Harmonic

variable [FiniteDimensional ℝ V] {τ : Type} {D : Spectrum V τ}
    [DiscreteTopology L] [IsZLattice ℝ L]

open MeasureTheory FlatLaw

theorem flat_bands {K : ℝ → Flat L → Flat L → ℝ} (k : Canonical K) :
    ∃ (τ : Type) (D : Spectrum V τ), Law L FlatLaw.emptyRoots D ∧ Presentation L D.profile ∧
      ∀ t, 0 < t → ∀ x y, K t (proj L x) (proj L y) = D.profile t (y-x) := by
  letI := borel V
  haveI : BorelSpace V := ⟨rfl⟩
  obtain ⟨d,B,rfl⟩ := basis_of_periods L
  letI := borel (Flat (periods B))
  haveI : BorelSpace (Flat (periods B)) := ⟨rfl⟩
  haveI := FlatLaw.compact (periods B)
  have law := law_expansion B
  refine ⟨_,_,law,⟨(expansion B).regular law.periodic,
    fun _ ht => ⟨_,scale_pos B ht,as_theta B ht⟩⟩,fun t ht x y => ?_⟩
  unfold Canonical at k
  rw [k.unique (intrinsic B) ht,as_theta B ht]
  exact congrArg (scale B t * ·) (descended_eq (flat_periodic _ t) (map_sub _ y x))

end
end PolarHeat.TypeA
