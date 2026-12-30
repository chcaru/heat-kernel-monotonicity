/-
The sum of the cosine squares and both normalized projections on the full edge line.
-/
import PolarHeat.SphereEdgeValues

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Harmonic

open scoped ContDiff
namespace Spheres
variable {J : Fin (n+1) → ℕ}

variable (h : Chart r f) (hj : j ≠ 0) (hk : k ≠ 0) (he : j ≠ k)
include h hj hk he

theorem edge_squares (u : ℝ) :
    ∑ i, coordinate r f (f 0 + u • direction f j k) i ^ 2 =
      ((n:ℝ)+1)-3 + 3*cos (π*u)^2 := by
  obtain ⟨a,b,c,d⟩ := edge_coordinates h hj hk he u
  let C := coordinate r f (f 0 + u • direction f j k)
  have hu := sum_subset (f := fun i => C i ^ 2 - 1) (subset_univ {0,j,k})
    (fun i _ hi => by simp [C,d i hi])
  rw [sum_sub_distrib] at hu
  simp [C,hj.symm,hk.symm,he,a,b,c] at hu
  linarith

theorem edge_pair (hs : 0 < s) (u : ℝ) :
    quadraticTerm r s f (f 0 + u • direction f j k) =
      (s+4)/2*((s+2)*(((n:ℝ)+1)-3+3*cos (π*u)^2)-((n:ℝ)+1)) := by
  rw [quadraticTerm,← sum_div,sum_sub_distrib,← mul_sum,edge_squares h hj hk he]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_one]
  field_simp

theorem edge_odd (s u : ℝ) :
    linearTerm r s f (f 0 + u • direction f j k) = (s+2)^(n+1) * (-(cos (π*u))^3) := by
  rw [linearTerm,edge_product h hj hk he]

end Spheres
end
end PolarHeat.ClassicalType
