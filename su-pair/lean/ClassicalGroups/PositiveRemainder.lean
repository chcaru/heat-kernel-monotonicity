/-
An absolutely summable nonnegative remainder after paying for each regular spectral label.
-/
import ClassicalGroups.EnergyToll

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.LateTime
noncomputable section

open Weyl Transitions Moves

variable {n r : ℕ} {b u t x : ℝ}


def lossTerm (t : ℝ) (m : Reg n) := bill n t * grant (record (cutoff n) m)
def response (t : ℝ) (m : Reg n) := decay t m.val.val
def totalLoss (n : ℕ) (t : ℝ) := ∑' m : Reg n, lossTerm t m

theorem loss_nn (t : ℝ) (m : Reg n) : 0 ≤ lossTerm t m :=
  mul_nonneg (bill_nn _ _) (grant_nn _)

theorem loss_sum (hn : 49 ≤ n) (t : ℝ) : Summable (lossTerm (n:=n) t) :=
  ((grant_sum hn).summable.comp_injective (record_inj (cutoff n))).mul_left _

theorem loss_le (hn : 49 ≤ n) (t : ℝ) : totalLoss n t ≤ bill n t * exp (n/6+2) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (allowance_le hn) (bill_nn _ _))
  rw [← ((grant_sum hn).mul_left (bill n t)).tsum_eq]
  exact Summable.tsum_le_tsum_of_inj (record (cutoff n)) (record_inj _)
    (fun _ _ => mul_nonneg (bill_nn _ _) (grant_nn _)) (fun _ => le_rfl)
    (loss_sum hn t) ((grant_sum hn).summable.mul_left _)

theorem orbit_cost (hn : 0 < n) (t : ℝ) (m : Reg n) :
    response t m = decay t (base n+draw (amounts m)) := by
  have he : response t m = decay t (sorted m) := by
    rw [response,sorted,decay,decay,Torus.casimir_permute,Transitions.wave,Transitions.wave,
      Torus.casimir_permute,permute,cosine,cosine,show ∑ i, (m.val.val ∘ Tuple.sort m.val.val) i =
      ∑ i, m.val.val i from Equiv.sum_comp _ _]
  obtain ⟨c,hc⟩ := form m
  rw [he,hc,decay,decay,energy_shift hn,Transitions.wave,Transitions.wave,cos_shift hn,
    size_shift,energy_shift hn]

theorem remainder_nn (hn : 49 ≤ n) (ht : cutoff n ≤ n*t) (m : Reg n) :
    0 ≤ response t m + lossTerm t m := by
  by_cases h : 0 ≤ response t m
  · exact add_nonneg h (loss_nn t m)
  have hp : 0 < n := by omega
  have he : cosine 1 m.val.val < 0 := by
    by_contra! he
    apply h
    rw [response,decay,Transitions.wave]
    have := energy_nonneg (show 2 ≤ n by omega) m.property
    positivity
  have hc : cosine 1 (base n+draw (amounts m)) < 0 := by
    obtain ⟨c,hform⟩ := form m
    have hh : cosine 1 m.val.val = cosine 1 (sorted m) := by
      rw [sorted,cosine,cosine,show ∑ i, (m.val.val ∘ Tuple.sort m.val.val) i =
        ∑ i, m.val.val i from Equiv.sum_comp _ _]
    rwa [hh,hform,cos_shift hp] at he
  rw [add_comm,← neg_le_iff_add_nonneg,orbit_cost hp,lossTerm,grant,record]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (charges hn (amounts m)) (by positivity)) (bill_nn _ _))
  have hh := mul_le_mul_of_nonneg_left (tilted_energy hn ht _ hc)
    (show 0 ≤ D (draw (amounts m))^2/(n.factorial:ℝ) by positivity)
  unfold charged
  rw [decay,Transitions.wave]
  unfold C D at *
  simp only [sq_abs,div_eq_mul_inv] at hh ⊢
  linarith only [hh]
end
end HeatKernel.FirstFoot.LateTime
