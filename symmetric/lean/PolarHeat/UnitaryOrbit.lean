/-
Translations on one Laplace eigenspace. The infinitesimal operator and its skew symmetry.
-/
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped ComplexConjugate
open Complex (I)

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A smooth abelian isometric action. The derivative is required only at zero. -/
structure Orbit (V E : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] where
  U : V → E ≃ₗᵢ[ℂ] E
  zero : ∀ y, U 0 y = y
  add : ∀ x v y, U (x+v) y = U x (U v y)
  diff : ∀ y, DifferentiableAt ℝ (fun x => U x y) 0

namespace Orbit

variable (A : Orbit V E)

lemma exchange (x v : V) (y : E) : A.U x (A.U v y) = A.U v (A.U x y) := by
  rw [← A.add,← A.add,add_comm]

def velocity (y : E) := fderiv ℝ (fun x => A.U x y) 0

lemma initial (v : V) (y : E) :
    HasDerivAt (fun t : ℝ => A.U (t • v) y) (A.velocity y v) 0 := by
  exact (A.diff y).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (by simpa using (hasDerivAt_id' (0:ℝ)).smul_const v)
    (by simp)

def tangent (v : V) : E →ₗ[ℂ] E where
  toFun y := A.velocity y v
  map_add' a b := by
    have he := A.initial v (a+b)
    simp only [map_add] at he
    exact he.unique ((A.initial v a).add (A.initial v b))
  map_smul' c a := by
    have he := A.initial v (c • a)
    simp only [map_smul] at he
    exact he.unique ((A.initial v a).const_smul c)

lemma skew (v : V) (a b : E) :
    inner ℂ a (A.tangent v b) + inner ℂ (A.tangent v a) b = 0 := by
  have he := (A.initial v a).inner ℂ (A.initial v b)
  simp only [LinearIsometryEquiv.inner_map_map,zero_smul,A.zero] at he
  exact he.unique (hasDerivAt_const _ _)

def generator (v : V) : E →ₗ[ℂ] E := (-I) • A.tangent v

lemma symmetric (v : V) : (A.generator v).IsSymmetric := by
  intro a b
  simp only [generator,LinearMap.smul_apply,inner_smul_left,inner_smul_right,map_neg,
    Complex.conj_I, neg_neg]
  rw [eq_neg_of_add_eq_zero_left (A.skew v a b)]
  ring

end Orbit
end
end PolarHeat
