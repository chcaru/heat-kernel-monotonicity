/-
Control every negative contribution to the central derivative.
-/
import ClassicalGroups.ColumnSeries

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.LateTime.Finite
noncomputable section

open Weyl Transitions Moves

variable {n r : ℕ} {b u t x : ℝ}

structure Sufficient (n : ℕ) (b u c : ℝ) : Prop where
  rank : 5 ≤ n
  low : 1 ≤ b
  tilt : 1 ≤ u
  small : ∀ i < n, q n b u i < 1
  reserve : (mark n : ℝ) < c*n^2*exp (-b)*exp (u*mark n)*volume n b u

variable {c : ℝ}

def loss (b u t : ℝ) (m : Reg n) := fee n b u t * ticket b u (encode m)
def total (n : ℕ) (b u t : ℝ) := ∑' m : Reg n, loss b u t m

theorem loss_nn (b u t : ℝ) (m : Reg n) : 0 ≤ loss b u t m :=
  mul_nonneg (fee_nn _ _ _ _) (ticket_nn _ _ _)

theorem converges (h : Sufficient n b u c) (t : ℝ) : Summable (loss (n:=n) b u t) :=
  ((ticket_sum h.small).summable.comp_injective encode_inj).mul_left _

theorem profit (h : Sufficient n b u c) (t : ℝ) :
    total n b u t < c*n^3*exp (-(n*t)) := by
  have hn : 0 < n := by linarith [h.rank]
  have hv : 0 < volume n b u := prod_pos fun i hi => sub_pos.mpr (h.small i (mem_range.mp hi))
  refine lt_of_le_of_lt (b := fee n b u t*(volume n b u)⁻¹) ?_ ?_
  · rw [← ((ticket_sum h.small).mul_left (fee n b u t)).tsum_eq]
    exact Summable.tsum_le_tsum_of_inj encode encode_inj
      (fun _ _ => mul_nonneg (fee_nn _ _ _ _) (ticket_nn _ _ _)) (fun _ => le_rfl)
      (converges h t) ((ticket_sum h.small).summable.mul_left _)
  rw [← div_eq_mul_inv,div_lt_iff₀ hv,fee,mul_right_comm (n:ℝ)]
  apply (mul_lt_mul_of_pos_left h.reserve (by positivity : 0 < n*exp (b-n*t-u*mark n))).trans_eq
  rw [exp_sub,exp_sub,exp_neg,exp_neg]
  field_simp

theorem remainder (hs : Sufficient n b u c) (ht : b ≤ n*t) (m : Reg n) :
    0 ≤ response t m + loss b u t m := by
  have hn := hs.rank
  by_cases h : 0 ≤ response t m
  · exact add_nonneg h (loss_nn b u t m)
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
  rw [add_comm,← neg_le_iff_add_nonneg,orbit_cost hp,loss,ticket,encode]
  rw [← canon_draw m] at hc ⊢
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pay hp b u m) (by positivity)) (fee_nn _ _ _ _))
  have hh := mul_le_mul_of_nonneg_right (energy hn hs.low hs.tilt ht _ hc)
    (show 0 ≤ D (draw (canon m))^2/(n.factorial:ℝ) by positivity)
  rw [decay,Transitions.wave]
  unfold C D at *
  simp only [sq_abs,div_eq_mul_inv] at hh ⊢
  linarith only [hh]
end
end HeatKernel.FirstFoot.LateTime.Finite
