/-
The subgroup preserving a continuous function is a compact subgroup of the pole stabilizer.
-/
import PolarHeat.RotInvariant
import PolarHeat.IsotropySplitting

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H X : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {M : SymmetricPair T H} [MetricSpace X]

namespace Orbit

variable (q : M.Orbit X) {U V : H →L[ℝ] H} {x : X} {F : Submodule ℝ T} (h : M.Flat F)

open Set
variable [CompactSpace X] {Z : Type} [TopologicalSpace Z] [T2Space Z] {f : X → Z}

theorem cont_action (y : X) :
    ContinuousOn (fun U => q.move U y) M.G := by
  apply (q.continuous.isClosedEmbedding q.inj).isEmbedding.continuousOn_iff.mpr
  exact (continuous_id.clm_apply (continuous_const (y := q.b y))).continuousOn.congr
    fun U hu => q.action hu y

/-- Stabilizer of a continuous function within the isotropy group. -/
def preserve (hf : Continuous f) : M.Isotropy where
  carrier := {U | U ∈ M.K ∧ ∀ y, f (q.move U y) = f y}
  subset := fun _ hu => hu.1
  compact := by
    haveI := isCompact_iff_compactSpace.mp M.K_compact
    have hc (y : X) : Continuous (fun U : M.K => f (q.move U.val y)) :=
      hf.comp (continuousOn_iff_continuous_restrict.mp
        ((q.cont_action y).mono (show M.K ⊆ M.G from fun _ hu => hu.1)))
    have he : {U | U ∈ M.K ∧ ∀ y, f (q.move U y) = f y} =
        Subtype.val '' {U : M.K | ∀ y, f (q.move U.val y) = f y} := by
      ext U
      exact ⟨fun hu => ⟨⟨U,hu.1⟩,hu.2,rfl⟩,by rintro ⟨u,hu,rfl⟩;exact ⟨u.2,hu⟩⟩
    rw [he,setOf_forall]
    exact (isClosed_iInter fun i => isClosed_eq (hc i) continuous_const).isCompact.image
      continuous_subtype_val
  one := ⟨M.K_one,fun y => congrArg f (q.move_one y)⟩
  mul := fun hu hv => ⟨M.K_mul hu.1 hv.1,fun y => by
    rw [q.mul hu.1.1 hv.1.1,hu.2,hv.2]⟩
  inv := by
    intro U hu
    refine ⟨M.K_inv hu.1,fun y => ?_⟩
    rw [← hu.2 (q.move (star U) y),← q.mul hu.1.1 (M.inv hu.1.1),(M.unitary hu.1.1).1,
      q.move_one]
end Orbit
end SymmetricPair
end
end PolarHeat
