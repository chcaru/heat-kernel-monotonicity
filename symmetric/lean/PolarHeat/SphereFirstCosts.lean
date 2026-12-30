/-
Strict increase in a single spherical degree and exact positions of the two candidate bands.
-/
import PolarHeat.SphereScale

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

variable {B : Fin (n+1) → ℕ} {T : (V → ℝ) →ₗ[ℝ] ℝ}

def pairDegree (i j : Fin (n+1)) : ℕ := if j = i then 2 else 0

theorem eigen_increasing (hs : 0 < s) : StrictMono (eigen s) := by
  intro a b h
  have he : (a:ℝ) < b := by exact_mod_cast h
  unfold eigen
  nlinarith [sq_lt_sq₀ (Nat.cast_nonneg (α := ℝ) a) (Nat.cast_nonneg b) |>.mpr he]

theorem total_mono (hs : 0 < s) (h : J ≤ B) :
    total s J ≤ total s B ∧ (total s J = total s B → J = B) := by
  have hf (i) (_ : i ∈ Finset.univ) := (eigen_increasing hs).monotone (h i)
  refine ⟨sum_le_sum hf,fun he => ?_⟩
  ext i
  exact (eigen_increasing hs).injective ((sum_eq_sum_iff_of_le hf).mp he _ (mem_univ i))

theorem pair_cost (s : ℝ) (i : Fin (n+1)) :
    total s (pairDegree i) = 2 * (s+2) := by
  rw [total,sum_eq_single i]
  · simp [eigen,pairDegree];ring
  · intro j _ he; simp [pairDegree,he,eigen]
  simp

theorem all_cost (s : ℝ) (n : ℕ) :
    total (n := n) s 1 = ((n:ℝ)+1)*(s+1) := by
  simp [total,eigen];ring

end Spheres
end
end PolarHeat.ClassicalType
