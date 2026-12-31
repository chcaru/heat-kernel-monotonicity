/-
Explicit rank-seven simple axes in the sum-zero hyperplane of eight-dimensional Euclidean space.
-/
import PolarHeat.DiagramMass

open Finset Real Filter
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Seven
noncomputable section

open Exceptional
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a : Fin 7 → V} {x y z u v : V} {i j : Fin 7}

def coords : Fin 7 → Fin 8 → ℤ := ![
  ![2,-2,0,0,0,0,0,0],
  ![-1,-1,-1,1,1,1,1,-1],
  ![0,2,-2,0,0,0,0,0],
  ![0,0,2,-2,0,0,0,0],
  ![0,0,0,2,-2,0,0,0],
  ![0,0,0,0,2,-2,0,0],
  ![0,0,0,0,0,2,-2,0]]

lemma check_coords : ∀ i j, (List.ofFn (fun t => coords i t * coords j t)).sum =
    4 * cartan i j := by decide +kernel

def raw (i : Fin 7) : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 (fun t => (coords i t : ℝ) / 2)

lemma raw_dot (i j : Fin 7) : ⟪raw i,raw j⟫ = (cartan i j : ℝ) := by
  rw [PiLp.inner_apply]
  have h := check_coords i j
  rw [List.sum_ofFn] at h
  have e : ∑ t,(coords i t:ℝ)*(coords j t:ℝ) = 4*(cartan i j:ℝ) := by exact_mod_cast h
  convert! congrArg (· / 4) e using 1
  · rw [Finset.sum_div]
    refine sum_congr rfl fun t _ => ?_
    simp [raw,RCLike.inner_apply]
    ring
  ring

end
end PolarHeat.Seven
