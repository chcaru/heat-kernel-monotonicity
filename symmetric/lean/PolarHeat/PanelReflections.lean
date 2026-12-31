/-
Generate only by the panel reflections, each of which acts by a symmetry of the flat data.
-/
import PolarHeat.ExtraGroup
import PolarHeat.ChamberClosure
import PolarHeat.CubeNormalizer
import PolarHeat.ExtraFromMass

open Filter Metric Finset Real MeasureTheory Module
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Enlarged
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y z u v : V} {r : ℝ} {S L : Submodule ℤ V}

open Harmonic
variable {ι : Type} [Fintype ι] {R : ι → Factor V} {n : ι → ℕ}
    {m : ℕ} {b : Fin (m+1) → V} {F : Set (Mirror V)} {T U : V ≃ₗᵢ[ℝ] V}

def reflections (b : Fin (m+1) → V) :=
  Subgroup.closure (Mirror.linear '' panels b)

theorem generated (p : PanelTests b L R) (h : Simple R) (hn : Natural R n) :
    reflections b ≤ symmetries R L n := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨w,hw,rfl⟩
  have hi : w.linear * w.linear = 1 := by ext y;exact w.invol y
  exact ClassicalType.mass_extra h hn (p.invariant w hw) hi (p.allowed w hw).2

variable [FiniteDimensional ℝ V] [DiscreteTopology L] [IsZLattice ℝ L]

theorem finite_reflections (p : PanelTests b L R) (h : Simple R) (hn : Natural R n) :
    Finite (reflections b) := by
  haveI : Finite (symmetries R L n) := finite_symmetries
  exact Finite.of_injective (Subgroup.inclusion (generated p h hn))
    (Subgroup.inclusion_injective _)
end
end PolarHeat.Enlarged
