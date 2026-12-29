/-
Finite triangular action of the polar differential operator on invariant trigonometric polynomials.
-/
import PolarHeat.RootContribution

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Harmonic
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE ContDiff

variable {x y v u w : V} {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L : Submodule ℤ V} {r t : ℝ}


def energy (R : ι → Factor V) (u : V) : ℝ :=
  ‖u‖^2 + (∑ i, (R i).m * |⟪u,(R i).a⟫|) / 2

def remainder (R : ι → Factor V) (u : V) (g : V → ℝ) :=
  ∑ i, (R i).m * |⟪u,(R i).a⟫| * row (R i).a u g

def action (R : ι → Factor V) (u : V) (g : V → ℝ) :=
  energy R u * g u + remainder R u g

def rate (e : ℝ) := (2*π)^2 * e

lemma energy_even (R : ι → Factor V) : Function.Even (energy R) :=
  fun _ => by simp [energy]

lemma action_eq (R : ι → Factor V) (u : V) (g : V → ℝ) :
    action R u g = ‖u‖^2*g u + ∑ i, (R i).m / 2 * string (R i).a u g := by
  simp only [action,energy,remainder,add_mul,add_assoc,Finset.sum_div,Finset.sum_mul,
    ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun _ _ => by unfold string;ring

lemma action_continuous (R : ι → Factor V) (v : V) :
    Continuous (fun x => action R v (atPoint x)) := by
  simp only [action_eq,string,row,atPoint,wave]
  fun_prop

lemma action_linear (R : ι → Factor V) (v : V) (T : (V → ℝ) →ₗ[ℝ] ℝ)
    (g : V → ℝ) (hg : ∀ w, T (wave w) = g w) :
    T (fun x => action R v (atPoint x)) = action R v g := by
  have h (a : V) : (fun x => row a v (atPoint x)) =
      ∑ j ∈ range (steps a v), wave (step a v j) := by ext x;simp [row,atPoint,Finset.sum_apply]
  have e : (fun x => action R v (atPoint x)) = energy R v • wave v +
      ∑ i, ((R i).m * |⟪v,(R i).a⟫|) • (fun x => row (R i).a v (atPoint x)) := by
    ext x
    simp only [action,remainder,Pi.add_apply,Pi.smul_apply,Finset.sum_apply,smul_eq_mul];rfl
  rw [e]
  simp only [map_add,map_smul,map_sum,h,hg,smul_eq_mul]
  rfl
end
end PolarHeat.Harmonic
