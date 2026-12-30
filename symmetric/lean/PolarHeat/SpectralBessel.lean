/-
Bessel bound and norm summability for the orthogonal spectral projections.
-/
import PolarHeat.SpectralSubspaces

open Filter Finset
open scoped Topology InnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Submodule ℂ H} {S : ℝ → Submodule ℂ H}
    {x y u v : H} {s t : ℝ} {z : ℂ}

namespace Diagonal
variable (d : Diagonal J S)
include d

lemma finite_inner (x : H) {a : Finset ℝ} (ht : t ∈ a) (hu : u ∈ S t) :
    ⟪u,∑ s ∈ a, d.part x s⟫_ℂ = ⟪u,x⟫_ℂ := by
  rw [inner_sum,sum_eq_single_of_mem t ht,d.part_inner x hu]
  exact fun s _ he => d.orthogonal hu (d.part_mem x s) he.symm

lemma bessel (x : H) (a : Finset ℝ) : ∑ t ∈ a, ‖d.part x t‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  let w := ∑ t ∈ a, d.part x t
  have hw : ⟪w,x-w⟫_ℂ = 0 := by
    rw [inner_sub_right,sub_eq_zero]
    unfold w
    rw [sum_inner,sum_inner]
    exact sum_congr rfl fun t ht => (d.finite_inner x ht (d.part_mem x t)).symm
  have he := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hw
  rw [add_sub_cancel] at he
  have hm : ‖w‖ ^ 2 = ∑ t ∈ a, ‖d.part x t‖ ^ 2 :=
    d.ortho.norm_sum (fun t => ⟨_,d.part_mem x t⟩) a
  rw [← hm]
  nlinarith [sq_nonneg ‖x-w‖]

lemma square_sum (x : H) : Summable (fun t => ‖d.part x t‖ ^ 2) :=
  summable_of_sum_le (fun _ => sq_nonneg _) (d.bessel x)

variable [CompleteSpace H]

lemma summable (x : H) : Summable (d.part x) :=
  (d.ortho.summable_iff_norm_sq_summable (fun t => ⟨_,d.part_mem x t⟩)).mpr (d.square_sum x)

end Diagonal

end
end PolarHeat.Harmonic
