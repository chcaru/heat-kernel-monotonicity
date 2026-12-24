/-
Periodization of odd forces. All rearrangements are justified by HasSum.
The sum over the one-period interaction matrix is skew-symmetric.
-/
import FirstFoot.Motion
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

/-- A decreasing positive-distance law, extended as an odd function. -/
structure Interaction (K : ℝ → ℝ) : Prop where
  odd : ∀ y, K (-y) = -K y
  anti : AntitoneOn K (Set.Ioi 0)

def Field (K : ℝ → ℝ) (X H : ℤ → ℝ) : Prop :=
  ∀ i : ℤ, HasSum (fun j : ℤ => K (X j - X i)) (H i)

theorem forceInteraction : Interaction force := ⟨force_neg, force_anti⟩

def wrapped (T : ℝ) (K : ℝ → ℝ) (y : ℝ) := ∑' j : ℤ, K (y+j*(2*T))

variable {n : ℕ} {T : ℝ} {X H : ℤ → ℝ} {K : ℝ → ℝ}

theorem OrderedLift.shift_int (hr : OrderedLift n T X) (i j : ℤ) :
    X (i + j*n) = X i + j*(2*T) := by
  rcases le_or_gt 0 j with hj|hj
  · have ht := hr.shift_mul i j.toNat
    rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg hj] at ht
    exact ht
  have ht := hr.shift_mul (i+j*n) (-j).toNat
  rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg (by omega : 0 ≤ -j),
    show i+j*n+(-j)*n = i by ring, Int.cast_neg] at ht
  linarith

theorem PeriodRow.period_pos (hr : PeriodRow n T X) : 0 < 2*T := by
  have h := hr.strict (show (0:ℤ) < 0+n by have := hr.degree; omega)
  rw [hr.shift] at h
  linarith

theorem wrapped_neg (hk : Interaction K) (T y : ℝ) :
    wrapped T K (-y) = -wrapped T K y := by
  unfold wrapped
  rw [← (Equiv.neg ℤ).tsum_eq (fun j : ℤ => K (-y+j*(2*T))), ← tsum_neg]
  refine tsum_congr fun j => ?_
  change K (-y+↑(-j)*(2*T)) = _
  rw [Int.cast_neg, show -y + -(j:ℝ)*(2*T) = -(y+j*(2*T)) by ring, hk.odd]

theorem wrapped_shift (K : ℝ → ℝ) (T y : ℝ) :
    wrapped T K (y+2*T) = wrapped T K y := by
  unfold wrapped
  rw [← (Equiv.addRight (1:ℤ)).tsum_eq (fun j : ℤ => K (y+j*(2*T)))]
  refine tsum_congr fun j => ?_
  change K _ = K (y+↑(j+1)*(2*T))
  push_cast
  congr 1
  ring

/-- Group an absolutely convergent Laurent series by residue class. -/
theorem residue_sum {f : ℤ → ℝ} {a : ℝ} (h : HasSum f a) (hn : 0 < n) (u : ℕ) :
    ∑ i ∈ Ico u (u+n), ∑' j : ℤ, f (i+j*n) = a := by
  letI : NeZero n := ⟨hn.ne'⟩
  let e : Fin n × ℤ ≃ ℤ :=
    ((Equiv.prodComm (Fin n) ℤ).trans (Int.divModEquiv n).symm).trans (Equiv.addLeft (u:ℤ))
  have hh : HasSum (fun p : Fin n × ℤ => f (↑(u+(p.1:ℕ)) + p.2*n)) a := by
    refine (e.hasSum_iff.mpr h).congr_fun fun p => ?_
    change _ = f (u + (p.2*n + ↑(p.1:ℕ)))
    push_cast
    congr 1
    ring
  rw [← hh.tsum_eq, hh.summable.tsum_prod, tsum_fintype,
      sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  exact (Fin.sum_univ_eq_sum_range (fun i => ∑' j : ℤ, f (↑(u+i)+j*n)) n).symm

namespace Field

theorem arranged (h : Field K X H) (hr : PeriodRow n T X) (i : ℤ) (u : ℕ) :
    ∑ j ∈ Ico u (u+n), wrapped T K (X j-X i) = H i := by
  have hn : 0 < n := by have := hr.degree; omega
  refine (sum_congr rfl ?_).trans (residue_sum (h i) hn u)
  intro j _
  refine tsum_congr fun k => ?_
  rw [hr.shift_int]
  congr 1
  ring

theorem series (h : Field K X H) (hr : PeriodRow n T X) (i j : ℤ) :
    Summable fun k : ℤ => K (X j-X i+k*(2*T)) := by
  have hn : (n:ℤ) ≠ 0 := by have := hr.degree; omega
  have he : Function.Injective (fun k : ℤ => j+k*n) :=
    fun _ _ hxy => mul_right_cancel₀ hn (add_left_cancel hxy)
  refine ((h i).summable.comp_injective he).congr fun k => ?_
  simp only [Function.comp_apply, hr.shift_int]
  congr 1
  ring

theorem periodic (h : Field K X H) (hr : PeriodRow n T X) (i : ℤ) :
    H (i+n) = H i := by
  rw [← h.arranged hr (i+n) 0, ← h.arranged hr i 0]
  refine sum_congr rfl fun j _ => ?_
  rw [hr.shift i, ← wrapped_shift K T (X j-(X i+2*T))]
  congr 1
  ring

end Field

end
end HeatKernel.FirstFoot
