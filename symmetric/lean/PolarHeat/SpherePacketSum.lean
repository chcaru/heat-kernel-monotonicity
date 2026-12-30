/-
Sign averaging replaces an invariant packet by the corresponding sum of tensor cosines.
-/
import PolarHeat.PartialCosines
import PolarHeat.ProductTrace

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

variable {A : Packet V} {S : Finset (Fin (n+1))}

theorem orbit_sum (h : Weights r 0 s f R) (hs : 0 < s) (p : Simple R)
    (ha : A.Symmetric R) (x : V) (S : Finset (Fin (n+1))) :
    A.weight (partialCos r f x S) = A.poly x := by
  induction S using Finset.induction_on with
  | empty =>
    refine A.weight_congr fun v _ => ?_
    simp only [partialCos,Finset.prod_empty,one_mul,Finset.compl_empty,Harmonic.wave]
    congr 1
    conv_rhs => rhs; rhs; rw [← restore h.toChart x]
    rw [inner_sum,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [phase,real_inner_smul_right]
    ring
  | @insert i U hi ih =>
    have ht := A.weight_congr (fun v _ => step h.toChart hi x v)
    rw [A.augment,A.invariant (symmetry h hs p ha i),A.scale,ih] at ht
    linarith

theorem product_form (h : Weights r 0 s f R) (hs : 0 < s) (p : Simple R)
    (ha : A.Symmetric R) :
    A.poly = ∑ v ∈ A.S, A.c v • (fun x => ∏ i, cos (phase r f x v i)) := by
  ext1 x
  rw [← orbit_sum h hs p ha x univ]
  simp [Packet.weight,partialCos,Finset.sum_apply]

end Spheres
end
end PolarHeat.ClassicalType
