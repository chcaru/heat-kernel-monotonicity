/-
Commutation of the infinitesimal translations follows by differentiating the action twice.
-/
import PolarHeat.UnitaryOrbit

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped ComplexConjugate
open Complex (I)

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

namespace Orbit

variable (A : Orbit V E)

lemma push (v x : V) (a : E) : A.U x (A.tangent v a) = A.tangent v (A.U x a) := by
  let F := (A.U x).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  have hp : HasDerivAt (fun t : ℝ => A.U x (A.U (t • v) a)) (A.U x (A.tangent v a)) 0 :=
    F.hasFDerivAt.comp_hasDerivAt _ (A.initial v a)
  simp_rw [A.exchange x] at hp
  exact hp.unique (A.initial v (A.U x a))

variable [FiniteDimensional ℂ E]

lemma commute (x v : V) : Commute (A.tangent x) (A.tangent v) := by
  let F := (LinearMap.toContinuousLinearMap (A.tangent x)).restrictScalars ℝ
  apply LinearMap.ext
  intro y
  have h : HasDerivAt (fun t : ℝ => A.tangent x (A.U (t • v) y))
      (A.tangent x (A.tangent v y)) 0 := F.hasFDerivAt.comp_hasDerivAt _ (A.initial v y)
  simp_rw [← A.push] at h
  exact h.unique (A.initial v (A.tangent x y))

lemma joint (x v : V) : Commute (A.generator x) (A.generator v) := by
  apply LinearMap.ext
  intro a
  change (-I) • A.tangent x ((-I) • A.tangent v a) =
    (-I) • A.tangent v ((-I) • A.tangent x a)
  rw [map_smul,map_smul]
  exact congrArg (fun z : E => (-I) • (-I) • z) (LinearMap.congr_fun (A.commute x v).eq a)

omit [FiniteDimensional ℂ E] in
lemma line (x : V) (a : E) (s : ℝ) :
    HasDerivAt (fun t : ℝ => A.U (t • x) a) (A.U (s • x) (A.tangent x a)) s := by
  have hp := (A.initial x (A.U (s • x) a)).scomp_of_eq s
    ((hasDerivAt_id' s).sub_const s) (sub_self s).symm
  rw [A.push]
  simpa only [Function.comp_def,← A.add,← add_smul,sub_add_cancel,one_smul]
    using! hp

end Orbit
end
end PolarHeat
