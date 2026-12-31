/-
The distinguished directions and all their identities transport along any reindexing.
-/
import PolarHeat.RotationSeed

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Module Submodule
variable {F : Submodule ℝ T} {a b c : F} {u z y : T}

variable {ι : Type} [DecidableEq ι]

namespace RotationSeed
variable {M} {f : ι → T} {o b i j k l : ι} (d : M.RotationSeed f o b A)
include d

lemma reindex {κ : Type} [DecidableEq κ] (e : ι ≃ κ) :
    M.RotationSeed (f ∘ e.symm) (e o) (e b) A := by
  refine ⟨e.injective.ne d.distinct,fun i => d.regular (e.symm i),?_,d.stabilizer,?_,?_,?_,?_⟩
  · intro i j k
    simp only [wheel,Function.comp_apply]
    simpa only [wheel,e.symm.injective.eq_iff] using d.action (e.symm i) (e.symm j) (e.symm k)
  · simpa using d.north
  · intro i hi
    exact d.square (fun h => hi (e.symm_apply_eq.mp h))
  · intro i hi hj
    simpa only [wheel,Function.comp_apply,Equiv.symm_apply_apply] using
      d.equator (i := e.symm i) (fun h => hi (e.symm_apply_eq.mp h))
        (fun h => hj (e.symm_apply_eq.mp h))
  simpa only [wheel,Function.comp_apply,Equiv.symm_apply_apply] using d.meridian

end RotationSeed

end SymmetricPair
end
end PolarHeat
