/-
For an empty root set the whole Euclidean translation group is the center, and the coroot lattice vanishes.
-/
import PolarHeat.FlatMirrors
import PolarHeat.CentralAction

open Filter
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open PDE Harmonic Harmonic.Alcove
variable {X : Type} [MetricSpace X] {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {ι : Type} {Q : ι → Factor V} {Λ : Submodule ℤ V}

open Manifold Bundle Deck
open scoped Manifold

variable [Fintype ι] [FiniteDimensional ℝ V]

variable {a : V → X} {S : X → X ≃ᵢ X}

omit [FiniteDimensional ℝ V] [Fintype ι] in
theorem empty_span (Q : ι → Factor V) [IsEmpty ι] : corootSpan Q = ⊥ := by
  simp [corootSpan]

def translations (Q : ι → Factor V) [IsEmpty ι] :
    CentralAction Q (corootSpan Q) id PointReflections.euclidean where
  central := ⟨⟨fun i => isEmptyElim i,fun i => isEmptyElim i⟩,
    fun i => isEmptyElim i,le_rfl,fun i => isEmptyElim i⟩
  move z x := x+z
  iso z _ := isometry_add_right z
  chart _ _ _ := rfl
  zero := add_zero
  add z _ w _ x := by abel
  free z _ w _ x := by rw [add_right_inj,empty_span,Submodule.mem_bot,sub_eq_zero]
  reverses _ _ _ _ := by simp only [PointReflections.euclidean_apply]; abel
  fixed x _ := ⟨x,fun i => isEmptyElim i,rfl⟩
end
end PolarHeat.Riemann
