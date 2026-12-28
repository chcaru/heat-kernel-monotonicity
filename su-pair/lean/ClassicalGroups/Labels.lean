/-
A single unshifted fundamental set of labels for summation and differentiation at scalar matrices.
-/
import ClassicalGroups.ScalarCenter

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Transitions
noncomputable section

open Turns Wronskians Weyl

variable {n : ℕ} {u : Vec n} {t : ℝ}

open Lattice

abbrev Label (n : ℕ) := {m : Fin n → ℤ // 0 ≤ ∑ i, m i ∧ (∑ i, m i) < n}
abbrev Sectors (n : ℕ) := Σ h : Fin n, Fiber n h.val

def flatten (s : Sectors n) : Label n :=
  ⟨s.2.val,by rw [s.2.property]; exact ⟨by positivity,by exact_mod_cast s.1.isLt⟩⟩

theorem flat_bijective (n : ℕ) : Function.Bijective (flatten (n := n)) := by
  constructor
  · rintro ⟨i,m,hm⟩ ⟨j,k,hk⟩ he
    change (⟨m,_⟩:Label n) = ⟨k,_⟩ at he
    have hh := congrArg Subtype.val he
    change m = k at hh
    subst k
    have h : i = j := Fin.ext (Int.ofNat_injective (hm.symm.trans hk))
    subst j
    rfl
  · rintro ⟨m,hm,hk⟩
    let j : Fin n := ⟨(∑ i, m i).toNat,by omega⟩
    exact ⟨⟨j,m,(Int.toNat_of_nonneg hm).symm⟩,rfl⟩

theorem full_sum (ht : 0 < t) (u : Vec n) :
    HasSum (fun m : Label n => summand t u m.val) ((n.factorial:ℂ) * kernel t u) := by
  let f := fun s : Sectors n => summand t u s.2.val
  have hs : Summable f := by
    apply Summable.of_norm
    rw [summable_sigma_of_nonneg (fun _ => norm_nonneg _)]
    exact ⟨fun _ => (Weyl.summable ht u _).norm,Summable.of_finite⟩
  rw [← (Equiv.ofBijective flatten (flat_bijective n)).hasSum_iff,Weyl.kernel,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) : (n.factorial:ℂ) ≠ 0)]
  exact HasSum.sigma_of_hasSum (hasSum_fintype (fun j : Fin n => sector t u j.val))
    (fun j => (Weyl.summable ht u j.val).hasSum) hs

def cosine (j : ℤ) (m : Fin n → ℤ) :=
  (root n j ^ ((∑ i, m i) - (Weyl.degree n : ℤ))).re

def wave (j : ℤ) (t : ℝ) (m : Fin n → ℤ) :=
  cosine j m * (size m ^ 2 * exp (-t * casimir m)) / n.factorial

theorem central_sum (b : Fin n) (j : ℤ) (ht : 0 < t) :
    HasSum (fun m : Label n => wave j t m.val) (density t (scalar b j)) := by
  have h := full_sum ht (lift b j)
  rw [density_lift b j ht] at h
  have hh := (Complex.hasSum_re h).div_const (n.factorial:ℝ)
  have hn : (n.factorial:ℝ) ≠ 0 := by positivity
  simp only [← Complex.ofReal_natCast,← Complex.ofReal_mul,Complex.ofReal_re,
    mul_div_cancel_left₀ _ hn] at hh
  refine hh.congr_fun fun m => ?_
  simp only [center_term,wave,cosine,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero]
end
end HeatKernel.FirstFoot.Transitions
