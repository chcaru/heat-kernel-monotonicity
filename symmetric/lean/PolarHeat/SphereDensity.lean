/-
The absolute Jacobi density in normalized angles on every sphere product.
-/
import PolarHeat.SphereRootMap
import PolarHeat.PolarDensity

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

theorem density {a : ℕ} {N : ι → ℕ} (h : Weights r 0 (a:ℝ) f R)
    (hs : 0 < (a:ℝ)) (p : Simple R) (hn : Natural R N) (x : V) :
    jac R N x = (∏ i, |sin (π*entry r f x i)|) ^ a := by
  obtain ⟨e,he⟩ := roots_equiv h hs p
  rw [jac,← Equiv.prod_comp e,← Finset.prod_pow]
  refine prod_congr rfl fun i _ => ?_
  have hm : N (e i) = a := by exact_mod_cast (hn (e i)).trans (he i).2
  rw [hm,entry]
  rcases (he i).1 with hi|hi <;> simp [hi,Factor.phase]

end Spheres
end
end PolarHeat.ClassicalType
