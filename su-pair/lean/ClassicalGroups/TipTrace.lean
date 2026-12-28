/-
The exact one-coordinate radial heat equation, including the transverse derivatives.
-/
import ClassicalGroups.TipDiagonal

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}


namespace Family

variable (F : Family n)

theorem pair_first (h : i ≠ j) (ha : i ≠ k) (r : ℝ) :
    pair F (tip i r) i k = curvature r * F.X i j r := by
  rw [pair,if_neg ha,F.A_last_eq ha h (tip_same ha h r),X]
  simp [gap,tip_val,ha.symm]

theorem pair_row (h : Triple i j k) (ha : i ≠ l) (r : ℝ) :
    ∑ b, pair F (tip i r) l b =
      curvature r * F.X i j r + ((n:ℝ)-2)*F.Y i j k r := by
  have he (b : Fin n) (hb : b ≠ i) (hb' : b ≠ l) : pair F (tip i r) l b = F.Y i j k r := by
    rw [pair,if_neg hb'.symm,F.A_tip h ha hb.symm hb'.symm r,
      show gap l b (tip i r) = 0 from sub_eq_zero.mpr (tip_same ha hb.symm r),curv_zero,one_mul,Y]
  rw [except_two ha he,pair_exchange F _ l i,F.pair_first h.ij ha]
  simp [pair]

theorem pair_head (h : i ≠ j) (r : ℝ) :
    ∑ b, pair F (tip i r) i b = ((n:ℝ)-1)*(curvature r * F.X i j r) := by
  rw [sum_head (mem_univ i) (fun a ha => F.pair_first h (mem_erase.mp ha).1.symm r)]
  simp [pair]

theorem trace_tip (h : Triple i j k) (r : ℝ) :
    F.trace (tip i r) = (F.X i j r + r * deriv (F.X i j) r) +
      (2*((n:ℝ)-1))*(curvature r * F.X i j r) + n*(n-2:ℝ)*F.Y i j k r := by
  have he := sum_head (mem_univ i)
    (fun a ha => F.pair_row h (mem_erase.mp ha).1.symm r)
  rw [F.pair_head h.ij,card_univ,Fintype.card_fin] at he
  unfold trace
  rw [he]
  have hh := F.trace_diag h r
  unfold M at hh
  rw [hh]
  ring

end Family
end
end HeatKernel.FirstFoot.Branches
