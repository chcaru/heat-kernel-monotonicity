/-
Summability of the centered tails gives a finite first absolute moment.
-/
import FirstFoot.CdfMass

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section


open IntegerLaw

namespace CDF

variable {c : ℤ → ℝ}

def cost (c : ℤ → ℝ) (z : ℤ × ℤ) :=
  if 0 < z.1 then (if z.1 < z.2 then diff c z.2 else 0)
  else (if z.2 ≤ z.1 then diff c z.2 else 0)

theorem cost_nonneg (hm : Monotone c) (z : ℤ × ℤ) : 0 ≤ cost c z := by
  unfold cost
  split_ifs <;> first | exact positive hm _ | exact le_rfl

theorem row (hm : Monotone c) (hs : Summable (residual c)) (i : ℤ) :
    HasSum (fun k => cost c (i,k)) |residual c i| := by
  rcases lt_or_ge 0 i with hi|hi
  · have hu := up_sum hs i
    have hn := hu.nonneg (fun k => by split <;> first | exact positive hm _ | exact le_rfl)
    simpa [cost,residual,stepOne,hi,abs_of_nonneg hn] using hu
  have hu := down_sum hs i
  have hn := hu.nonneg (fun k => by split <;> first | exact positive hm _ | exact le_rfl)
  simpa [cost,residual,stepOne,hi.not_gt,abs_of_nonneg hn] using hu

theorem column (c : ℤ → ℝ) (k : ℤ) :
    ∑' i, cost c (i,k) = |(k:ℝ)-1| * diff c k := by
  let a := min 1 k
  let b := max 1 k
  have hv (i : ℤ) (hi : i ∈ Ico a b) : cost c (i,k) = diff c k := by
    rw [mem_Ico] at hi
    unfold a b at hi
    simp only [cost]
    split_ifs <;> first | rfl | omega
  rw [tsum_eq_sum (s := Ico a b)]
  · rw [sum_congr rfl (g := fun _ => diff c k) hv,sum_const,Int.card_Ico,nsmul_eq_mul,
      ← Int.cast_natCast,Int.toNat_of_nonneg (show 0 ≤ b-a by unfold a b; omega)]
    congr 1
    rcases le_or_gt 1 k with hk|hk
    · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hk))]
      simp [a,b,min_eq_left hk,max_eq_right hk]
    rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hk.le))]
    simp [a,b,min_eq_right hk.le,max_eq_left hk.le]
  intro i hi
  rw [mem_Ico] at hi
  unfold a b at hi
  simp only [cost]
  split_ifs <;> first | rfl | omega

theorem moment (hm : Monotone c) (hs : Summable (residual c)) :
    Summable fun k : ℤ => (k:ℝ) * diff c k := by
  have ht : Summable (cost c) := by
    refine (summable_prod_of_nonneg (cost_nonneg hm)).mpr ⟨fun i => (row hm hs i).summable,?_⟩
    exact hs.abs.congr fun i => (row hm hs i).tsum_eq.symm
  have ha := ht.prod_symm.prod.congr (column c)
  refine Summable.of_norm_bounded (ha.add (prob hs).summable) fun k => ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (positive hm _)]
  have hv := abs_add_le ((k:ℝ)-1) 1
  rw [sub_add_cancel,abs_one] at hv
  simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right hv (positive hm k)

def law (hm : Monotone c) (hs : Summable (residual c)) : IntegerLaw where
  mass := diff c
  positive := positive hm
  probability := prob hs
  integrable := moment hm hs

theorem recover (hm : Monotone c) (hs : Summable (residual c)) :
    (law hm hs).cdf = c := funext fun i => (down_sum hs i).tsum_eq

end CDF

end
end HeatKernel.FirstFoot
