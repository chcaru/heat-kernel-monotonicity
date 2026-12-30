/-
Adding the current orbit cancels its internal frequencies in the inhomogeneous equation.
-/
import PolarHeat.PositiveOrbitSums

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

open Dynkin
variable {U T : V ≃ₗᵢ[ℝ] V} {m n : ℕ}

variable {A B C D : Functional V} {g h : V → ℝ}

/-- The inhomogeneous triangular equation evaluated on all tests. -/
def Solve (R : ι → Factor V) (e : ℝ) (A B : Functional V) : Prop :=
  ∀ g, e * A g - A (fun x => action R x g) = B g

lemma Solve.combine (ha : Solve R e A B) (hc : Solve R e C D) :
    Solve R e (A+C) (B+D) := by
  intro g
  simp only [LinearMap.add_apply]
  rw [← ha g,← hc g]
  ring

lemma Solve.scale (c : ℝ) (ha : Solve R e A B) : Solve R e (c • A) (c • B) := by
  intro g
  simp only [LinearMap.smul_apply,smul_eq_mul]
  rw [← ha g]
  ring

lemma Solve.sum {J : Type} [Fintype J] (F G : J → Functional V)
    (h : ∀ j, Solve R e (F j) (G j)) : Solve R e (∑ j, F j) (∑ j, G j) := by
  intro g
  simp only [LinearMap.sum_apply,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun j _ => h j g

variable [Fintype (group R)]

def nextTerms (R : ι → Factor V) [Fintype (group R)] (u : V) : Functional V :=
  ∑ j : Interior R u, coeff R u j • average R (node R u j)

lemma Solve.extend (p : CentralForm R L) (w : Weyl R) (hu : integerOn L u)
    (h : Solve R e A (nextTerms R u)) :
    Solve R e (average R u + A) ((e-energy R u) • average R u) := by
  intro g
  have ht := h g
  simp only [nextTerms,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] at ht
  simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  rw [orbit_triangular p w hu,← ht]
  ring

end
end PolarHeat.Harmonic
