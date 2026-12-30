/-
Bounded level multipliers act on convergent Hilbert expansions, with the same norm bound.
-/
import PolarHeat.DiagonalEigen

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

variable {c : ℝ → ℂ} {C : ℝ}

lemma multiplier_bound (hc : ∀ t, S t ≠ ⊥ → ‖c t‖ ≤ C) (x : H) (t : ℝ) :
    ‖c t • d.part x t‖ ^ 2 ≤ C^2 * ‖d.part x t‖^2 := by
  by_cases he : S t = ⊥
  · have hh := d.part_mem x t
    rw [he,Submodule.mem_bot] at hh
    simp [hh]
  rw [norm_smul,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hc t he) _) (sq_nonneg _)

lemma multiplier_finite (hc : ∀ t, S t ≠ ⊥ → ‖c t‖ ≤ C) (hp : 0 < C) (x : H) (a : Finset ℝ) :
    ‖∑ t ∈ a, c t • d.part x t‖ ≤ C * ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ C * ‖x‖),mul_pow]
  have he : ‖∑ t ∈ a, c t • d.part x t‖^2 = ∑ t ∈ a, ‖c t • d.part x t‖ ^ 2 :=
    d.ortho.norm_sum (fun t => ⟨_,(S t).smul_mem (c t) (d.part_mem x t)⟩) a
  rw [he]
  apply le_trans (sum_le_sum fun t _ => d.multiplier_bound hc x t)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (d.bessel x a) (sq_nonneg _)

variable [CompleteSpace H]

theorem multiplier_sum (hc : ∀ t, S t ≠ ⊥ → ‖c t‖ ≤ C) (x : H) :
    Summable (fun t => c t • d.part x t) := by
  apply (d.ortho.summable_iff_norm_sq_summable
    (fun t => ⟨_,(S t).smul_mem (c t) (d.part_mem x t)⟩)).mpr
  exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (d.multiplier_bound hc x)
    ((d.square_sum x).mul_left (C^2))

end Diagonal

end
end PolarHeat.Harmonic
