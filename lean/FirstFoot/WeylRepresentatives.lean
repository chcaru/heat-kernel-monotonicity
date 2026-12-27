/-
Each class of integer lists under translation has exactly one
representative whose sum lies from zero to n-1.
-/
import FirstFoot.WeylCube
import FirstFoot.WeylWeight

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Weyl
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {n : ℕ} {t : ℝ} {u : Vec n}

theorem representative (b : Fin n) (p : Fin n → ℤ) :
    ∃ h : Fin n, ∃ m : Fiber n h.val,
      relative b m.val = relative b p ∧ ∀ t : ℝ, weight t m.val = weight t p := by
  let s := ∑ i, p i
  have hn : (0:ℤ) < n := by have := b.isLt; omega
  have hlo := Int.emod_nonneg s hn.ne'
  have hhi := Int.emod_lt_of_pos s hn
  let h : Fin n := ⟨(s%n).toNat,by omega⟩
  have hh : (h.val:ℤ) = s % n := Int.toNat_of_nonneg hlo
  let c := s / (n:ℤ)
  have hm : ∑ i, (p i - c) = (h.val:ℤ) := by
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,hh]
    change s - n * (s/(n:ℤ)) = _
    linarith [Int.emod_add_mul_ediv s n]
  refine ⟨h,⟨_,hm⟩,?_,fun t => weight_shift t p c⟩
  funext i
  exact sub_sub_sub_cancel_right _ _ _

theorem representative_unique (b : Fin n) (h k : Fin n)
    (m : Fiber n h.val) (p : Fiber n k.val)
    (he : relative b m.val = relative b p.val) :
    h = k ∧ m.val = p.val := by
  let c := m.val b - p.val b
  have hm (i : Fin n) : m.val i = p.val i + c := by
    have hi := congrFun he i
    unfold relative at hi
    unfold c
    omega
  have hs : (h.val:ℤ) = k.val + n*c := by
    rw [← m.property,funext hm,sum_add_distrib,p.property,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul]
  have hn : (0:ℤ) < n := by have := b.isLt; omega
  have hc : c = 0 := by
    rcases lt_trichotomy c 0 with hc | hc | hc
    · have := mul_le_mul_of_nonneg_left (show c ≤ -1 by omega) hn.le
      omega
    · exact hc
    · have := mul_le_mul_of_nonneg_left (show 1 ≤ c by omega) hn.le
      omega
  rw [hc,mul_zero,add_zero] at hs
  exact ⟨Fin.ext (by exact_mod_cast hs),funext fun i => (hm i).trans (by rw [hc,add_zero])⟩

end
end HeatKernel.FirstFoot.Weyl
