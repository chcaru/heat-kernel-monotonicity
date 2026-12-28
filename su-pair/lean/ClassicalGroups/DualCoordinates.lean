/-
Finite-dimensional double-dual coordinates and evaluation in the two slots.
-/
import ClassicalGroups.GlobalDivision
import Mathlib.LinearAlgebra.Dual.Lemmas

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.ClassicalGroups.Matching
noncomputable section

open Set

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]


abbrev Co (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] := V →L[ℝ] ℝ

def reflex : V ≃L[ℝ] Co (Co V) :=
  let e : Module.Dual ℝ V ≃ₗ[ℝ] Co V := LinearMap.toContinuousLinearMap
  ((Module.evalEquiv ℝ V).trans (e.symm.dualMap.trans
    LinearMap.toContinuousLinearMap)).toContinuousLinearEquiv

theorem reflex_eval (x : V) (l : Co V) : reflex x l = l x := rfl

theorem reflex_back (L : Co (Co V)) (l : Co V) :
    l (reflex.symm L) = L l := by
  rw [← reflex_eval,ContinuousLinearEquiv.apply_symm_apply]

theorem co_ext {x y : V} (h : ∀ l : Co V, l x = l y) : x = y :=
  reflex.injective (ContinuousLinearMap.ext h)

def dualAction (A : V →L[ℝ] V) : Co V →L[ℝ] Co V :=
  (ContinuousLinearMap.compL ℝ V V ℝ).flip A

def cross (A : Co V →L[ℝ] V) (B : Co V →L[ℝ] Co V) : Co V →L[ℝ] V :=
  reflex.symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.compL ℝ (Co V) V ℝ).flip A |>.comp B)

theorem cross_eval (A : Co V →L[ℝ] V) (B : Co V →L[ℝ] Co V) (p q : Co V) :
    q (cross A B p) = B p (A q) := reflex_back _ _


scoped instance (priority := high) coGroup : NormedAddCommGroup (Co V) :=
  ContinuousLinearMap.toNormedAddCommGroup
scoped instance (priority := high) coSpace : NormedSpace ℝ (Co V) :=
  ContinuousLinearMap.toNormedSpace
theorem cross_smooth : ContDiff ℝ ∞
    (fun z : (Co V →L[ℝ] V) × (Co V →L[ℝ] Co V) => cross z.1 z.2) := by
  exact contDiff_const.clm_comp ((((ContinuousLinearMap.compL ℝ (Co V) V ℝ).flip).contDiff.comp
    contDiff_fst).clm_comp contDiff_snd)
end
end HeatKernel.ClassicalGroups.Matching
