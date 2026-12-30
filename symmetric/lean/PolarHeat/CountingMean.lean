/-
Counting probability preserves constants and commutes with multiplication by a lifted function.
-/
import PolarHeat.LocalSheets

open Filter Metric Bundle
open scoped Topology

namespace PolarHeat.Riemann
noncomputable section

namespace Fibre
variable {X Y : Type} [MetricSpace X] [MetricSpace Y] {p : X → Y} {y : Y}
    [CompactSpace X] (c : LocalCover p)

theorem mean_bound {g : X → ℝ} {C : ℝ} (hg : ∀ x, |g x| ≤ C) (y : Y) :
    |mean c g y| ≤ C := by
  letI := count c y
  haveI := inhabited c y
  have hp : 0 < (Fintype.card (p ⁻¹' {y}) : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold mean
  rw [abs_mul,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa using Finset.sum_le_sum (s := Finset.univ)
    (fun (i : p ⁻¹' {y}) _ => hg i)

theorem subtract (g : X → ℝ) (a : ℝ) (y : Y) :
    mean c (fun x => g x - a) y = mean c g y - a := by
  letI := count c y
  haveI := inhabited c y
  have hp : 0 < (Fintype.card (p ⁻¹' {y}) : ℝ) := by exact_mod_cast Fintype.card_pos
  simp only [mean,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_sub,inv_mul_cancel_left₀ hp.ne']

theorem multiply (g : X → ℝ) (h : Y → ℝ) (y : Y) :
    mean c (fun x => h (p x) * g x) y = h y * mean c g y := by
  letI := count c y
  unfold mean
  rw [mul_left_comm,Finset.mul_sum _ _ (h y)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [show p (i : X) = y from i.2]

end Fibre
end
end PolarHeat.Riemann
