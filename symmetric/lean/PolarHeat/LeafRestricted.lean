/-
Restricted coordinates on a factor with exactly the induced root data and the intersection lattice.
-/
import PolarHeat.SideFrame
import PolarHeat.LeafDifferential
import PolarHeat.ManifoldList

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

variable {D : Submodule ℝ T} {v w : T}

open Submodule

namespace Leaf
variable {q} [FiniteDimensional ℝ T] (l : q.Leaf D)

open Bundle Manifold
open scoped Manifold

variable [CompactSpace X]

open Riemann Deck
variable {S : Submodule ℝ F} [Fintype (M.Root F)] (p : M.Partition h S)
    (a : q.Leaf (M.side S))

def restricted (a : q.Leaf (M.side S)) (p : M.Partition h S) :
    letI := a.atlas
    letI := a.manifold
    letI := a.speeds.tensor
    Restricted (M.side S) (q.piece (M.side S)) (rootsIn (M.roots h) S)
      (periodsIn (M.periods h) S) := by
  letI := a.atlas
  letI := a.manifold
  letI := a.speeds.tensor
  refine {
    simple := ⟨fun i => M.positive_rank h i.val,?_⟩
    nonzero := fun i he => M.roots_ne h i.1 (congrArg S.subtype he)
    J := M.localFrame h p
    expo := q.param (M.side S)
    smooth := a.smooth_param
    initial := a.initial
    rays := q.param_ray
    periods := fun v => ?_
    jacobi := fun v w => ?_ }
  · intro i j e
    exact Subtype.ext ((M.simple h).distinct i.1 j.1
      (e.imp (congrArg S.subtype) (congrArg S.subtype)))
  · change q.param (M.side S) (M.localAxis h S v) = q.param (M.side S) 0 ↔ _
    rw [q.param_zero,← Subtype.val_injective.eq_iff]
    change q.exp (v.val:T) = q.o ↔ _
    rw [← q.inj.eq_iff,q.image,q.center]
    exact Iff.rfl
  · change ‖mfderiv 𝓘(ℝ,M.side S) 𝓘(ℝ,M.side S) (q.param (M.side S))
      (M.localAxis h S v) w‖ ^ 2 = (M.localFrame h p).form v w
    rw [a.differential,M.local_form]
    exact congrArg (fun z : T => ‖z‖^2) (a.d.velocity_flat h v.val (show M.side S from w).val)

end Leaf
end Orbit
end SymmetricPair
end
end PolarHeat
