/-
The cosine coordinates on the three-axis edge of the even lattice.
-/
import PolarHeat.QuadraticSphere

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

theorem edge_coordinates (u : ℝ) :
    let C := coordinate r f (f 0 + u • direction f j k)
    C 0 = -cos (π*u) ∧ C j = cos (π*u) ∧ C k = cos (π*u) ∧
      ∀ i ∉ ({0,j,k} : Finset _), C i = 1 := by
  dsimp only
  simp only [coordinate,entry,direction,inner_add_right,inner_neg_right,
    real_inner_smul_right,h.dual]
  refine ⟨?_,?_,?_,?_⟩
  · simp [hj.symm,hk.symm,← sub_eq_add_neg,show π*(1-u)=π-π*u by ring,cos_pi_sub]
  · simp [hj,he]
  · simp [hk,he.symm]
  intro i hi
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi
  simp [hi.1,hi.2.1,hi.2.2]

theorem edge_product (u : ℝ) :
    ∏ i, coordinate r f (f 0 + u • direction f j k) i = -(cos (π*u))^3 := by
  obtain ⟨a,b,c,d⟩ := edge_coordinates h hj hk he u
  rw [← prod_subset (subset_univ {0,j,k}) (fun i _ hi => d i hi)]
  simp [hj.symm,hk.symm,he,a,b,c]
  ring

end Spheres
end
end PolarHeat.ClassicalType
