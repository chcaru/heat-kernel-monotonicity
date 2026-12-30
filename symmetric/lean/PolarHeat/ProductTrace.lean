/-
Euclidean trace in physical axes of common squared length r.
-/
import PolarHeat.SignedCoordinates
import PolarHeat.TraceInvariant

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


open scoped ContDiff
namespace Spheres
variable {J : Fin (n+1) → ℕ}

theorem restore (h : Chart r f) (x : V) : ∑ i, entry r f x i • f i = x := by
  apply h.ext
  intro j
  unfold entry
  simp [inner_sum,real_inner_smul_right,h.dual]

theorem trace (h : Chart r f) (B : V →L[ℝ] V →L[ℝ] ℝ)
    (e : OrthonormalBasis ι ℝ V) :
    ∑ i, B (e i) (e i) = r⁻¹ * ∑ j, B (f j) (f j) := by
  calc
    _ = ∑ i, ∑ j, entry r f (e i) j * B (e i) (f j) := by
      refine sum_congr rfl fun i _ => ?_
      have he := congrArg (B (e i)) (restore h (e i))
      simpa only [map_sum,map_smul,smul_eq_mul] using he.symm
    _ = _ := by
      rw [sum_comm,mul_sum]
      refine sum_congr rfl fun j _ => ?_
      have he := congrArg (fun v => B v (f j)) (e.sum_repr (f j))
      dsimp at he
      rw [← he]
      simp only [entry,rescale,real_inner_smul_left,map_sum,map_smul,_root_.sum_apply,
        smul_apply,smul_eq_mul,OrthonormalBasis.repr_apply_apply,
        real_inner_comm (f j),mul_sum,mul_assoc]

end Spheres
end
end PolarHeat.ClassicalType
