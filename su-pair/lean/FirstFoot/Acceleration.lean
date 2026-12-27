/-
Lemma 7.1, the lower bound on the acceleration. The input is the full
bilateral Calogero–Moser equation, with no cutoff or tail hypothesis.
-/
import FirstFoot.Contributions
import FirstFoot.Windows
import FirstFoot.PeriodRow

open Finset Real Set Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

/-- The force law (11), in its absolutely convergent form. The factor
at j = i vanishes by the convention for real division by zero in Lean. -/
def ForceLaw (X F : ℤ → ℝ) : Prop :=
  ∀ i : ℤ, HasSum (fun j : ℤ => force (X j-X i)) (F i)

variable {n : ℕ} {T a : ℝ} {X F : ℤ → ℝ}

def siteTerm (n : ℕ) (X : ℤ → ℝ) (a : ℝ) (i : ℤ) :=
  contribution (gap X) (spanGap n X) a (X i-X 1)

theorem ForceLaw.series (hf : ForceLaw X F) (n : ℕ) (a : ℝ) :
    HasSum (siteTerm n X a) (gap F - a*spanGap n F) := by
  have h := (((hf 1).mul_left (1+a)).sub (hf 0)).sub ((hf (n-2)).mul_left a)
  rw [show gap F - a*spanGap n F = (1+a)*F 1 - F 0 - a*F (n-2) by
    unfold gap spanGap; ring]
  refine h.congr_fun fun i => ?_
  unfold siteTerm contribution gap spanGap
  rw [show X i - X 1 + (X 1 - X 0) = X i - X 0 by ring,
    show X i - X 1 - (X (n-2) - X 1) = X i - X (n-2) by ring]

namespace PeriodRow

theorem left_sites (hr : PeriodRow n T X) (hle : a * spanGap n X ≤ gap X)
    (i : ℤ) (hi : i < 0) : 0 ≤ siteTerm n X a i := by
  rw [siteTerm, show X i-X 1 = -(X 0-X i + gap X) by rw [gap]; ring]
  exact contribution_left hr.gap_pos hr.span_pos hle (sub_pos.mpr (hr.strict hi))

theorem right_sites (hr : PeriodRow n T X) (hg : OuterGaps X) (ha : 1 ≤ a)
    (m : ℕ) :
    -a * (n * (13/40) * force (gap X)) ≤
      ∑ j ∈ range m, ∑ i ∈ range n, siteTerm n X a (↑(n-1+i:ℕ) + ↑j*(n:ℤ)) := by
  have hn := hr.degree
  refine (mul_le_mul_of_nonpos_left ((hr.right_distances hg).bound m)
    (show -a ≤ 0 by linarith)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hpos := sub_pos.mpr (hr.strict (show (n:ℤ)-2 < ↑(n-1+i:ℕ) + ↑j*(n:ℤ) by
    have : 0 ≤ (j:ℤ)*n := by positivity
    omega))
  rw [siteTerm]
  rw [hr.shift_mul, show (↑(n-1+i:ℕ):ℤ) = n-1+i by omega] at hpos ⊢
  rw [show X (n-1+i) + ↑j*(2*T)-X 1 =
    spanGap n X + (X (n-1+i) - X (n-2) + ↑j*(2*T)) by unfold spanGap; ring]
  exact contribution_right hr.gap_pos hr.span_pos ha (by linarith only [hpos])

theorem core_sites (hr : PeriodRow n T X) (ha : 1 ≤ a) :
    (1+2*a)*force (spanGap n X) - (2+a)*force (gap X) +
      8*((n:ℝ)-4)*force (spanGap n X) ≤
    ∑ i ∈ range (n-1), siteTerm n X a i := by
  have hn := hr.degree
  have hint : ∑ _ ∈ Finset.Ico 2 (n-2), 8*force (spanGap n X) ≤
      ∑ i ∈ Finset.Ico 2 (n-2), siteTerm n X a i := by
    refine sum_le_sum fun i hi => ?_
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.mp hi
    refine contribution_inside hr.gap_pos ha (sub_pos.mpr (hr.strict (by omega))) ?_
    exact sub_lt_sub_right (hr.strict (by omega)) _
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul, show n-2-2 = n-4 by omega,
    Nat.cast_sub hn, Nat.cast_ofNat] at hint
  have ht : siteTerm n X a 0 + siteTerm n X a 1 + siteTerm n X a (n-2) =
      (1+2*a)*force (spanGap n X) - (2+a)*force (gap X) +
        (a-1)*force (gap X+spanGap n X) := by
    unfold siteTerm
    rw [sub_self, show X 0-X 1 = -gap X by rw [gap]; ring]
    exact contribution_three _ _ _
  rw [show n-1 = n-2+1 by omega, sum_range_succ, range_eq_Ico,
    sum_eq_sum_Ico_succ_bot (by omega), sum_eq_sum_Ico_succ_bot (by omega)]
  simp only [Nat.zero_add, Nat.cast_zero, Nat.cast_one, show (↑(n-2:ℕ):ℤ) = n-2 by omega]
  linarith only [hint, ht, mul_nonneg (sub_nonneg.mpr ha) (force_pos (add_pos hr.gap_pos hr.span_pos)).le]

/-- Single acceleration estimate with n-4 interior sites.
The constant 13/40 is uniform, even if the interval is empty. -/
theorem acceleration (hr : PeriodRow n T X) (hg : OuterGaps X) (hf : ForceLaw X F)
    (ha : 1 ≤ a) (hle : a * spanGap n X ≤ gap X) :
    (1+2*a)*force (spanGap n X) - (2+a)*force (gap X) +
      8*((n:ℝ)-4)*force (spanGap n X) - a*(n*(13/40)*force (gap X)) ≤
    gap F - a*spanGap n F := by
  have hn := hr.degree
  have h := series_lower (by omega : 0 < n) (n-1) (hf.series n a)
    (hr.left_sites hle) (hr.right_sites hg ha)
  linarith only [h, hr.core_sites ha]

end PeriodRow

end
end HeatKernel.FirstFoot
