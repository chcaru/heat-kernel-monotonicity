/-
The contribution at the first level has a positive coefficient.
Using real parts makes the defining and dual terms identical.
-/
import CommonRay.Trace

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Gaussian Lattice RayCount Laurent Contour Sampling

variable {n : ℕ}

variable {t : ℝ} {u : Vec n}

def mode (t : ℝ) (u : Vec n) (m : Fin n → ℤ) := (Weyl.summand t u m).re

theorem shift_mode (hn : 0 < n) (m : Fin n → ℤ) (c : ℤ) (t : ℝ) (hu : ∑ i, u i = 0) :
    mode t u (fun i => m i + c) = mode t u m := by
  have hd : dimension (fun i => m i + c) = dimension m := by
    rw [← character_origin,← character_origin,character_shift hn _ _ (by simp)]
  rw [mode,mode,Weyl.summand,Weyl.summand,hd,character_shift hn m c hu,translate]

theorem cosine_zero (n : ℕ) : cosine (0 : Vec n) = n := by simp [cosine]

theorem step_mode (hn : 0 < n) {k : ℕ} (hk : k=1 ∨ k=n-1)
    (t : ℝ) (hu : ∑ i, u i = 0) :
    mode t u (step n k) = (n:ℝ) * exp (-t * casimir (step n k)) * cosine u := by
  rw [mode,Weyl.summand,step_dimension hn hk]
  rcases hk with rfl|rfl
  · rw [first_character hn hu,Complex.mul_re,Complex.mul_re,real_trace]
    simp only [Complex.ofReal_re,Complex.ofReal_im,Complex.natCast_re,Complex.natCast_im]
    ring
  rw [last_character hn hu,Complex.mul_re,Complex.mul_re,Complex.conj_re,real_trace]
  simp only [Complex.ofReal_re,Complex.ofReal_im,Complex.natCast_re,Complex.natCast_im]
  ring

theorem gap_pos (hn : 2 ≤ n) : 0 < gap n := by
  have hh : (2:ℝ) ≤ n := by exact_mod_cast hn
  exact div_pos (by nlinarith) (by linarith)

theorem modes (hn : 2 ≤ n) (m : Fin n → ℤ) (ht : 0 < t) :
    (∀ u : Vec n, mode t u m = 0) ∨
    (casimir m = 0 ∧ ∀ u : Vec n, ∑ i, u i = 0 → mode t u m = 1) ∨
    (casimir m = gap n ∧ ∀ u : Vec n, ∑ i, u i = 0 →
      mode t u m = (n:ℝ) * exp (-t * gap n) * cosine u) ∨
    gap n < casimir m := by
  have hp : 0 < n := by omega
  by_cases hi : Function.Injective m
  · obtain ⟨p,hs⟩ := sorted hi
    have he (u : Vec n) : mode t u m = mode t u (m ∘ p) :=
      congrArg Complex.re (permute_summand ht u m p).symm
    have hc := Torus.casimir_permute m p
    right
    rcases classes hp hs with ⟨c,hc'⟩|⟨k,hk,c,hh⟩|h
    · left
      rw [hc',translate,casimir_trivial hp] at hc
      refine ⟨hc.symm,fun v hv => ?_⟩
      rw [he,hc',shift_mode hp _ _ _ hv,mode,Weyl.summand,dimension_trivial,
        character_trivial hv,casimir_trivial hp]
      simp
    · right
      left
      have hk' : casimir (step n k) = gap n := by
        have h1 : 0 < k := by omega
        have h2 : k < n := by omega
        exact (step_min hp h1 h2).2.mpr hk
      rw [hh,translate,hk'] at hc
      exact ⟨hc.symm,fun v hv => by
        rw [he,hh,shift_mode hp _ _ _ hv,step_mode hp hk _ hv,hk']⟩
    · exact Or.inr (Or.inr (hc ▸ h))
  exact Or.inl fun v => by rw [mode,Weyl.singular t v hi,Complex.zero_re]

def coefficient (t : ℝ) (m : Fin n → ℤ) :=
  if casimir m = gap n then mode t 0 m / n else 0

theorem low_constant (hn : 2 ≤ n) (hu : ∑ i, u i = 0) (ht : 0 < t)
    {m : Fin n → ℤ} (hm : casimir m < gap n) :
    mode t u m = mode t 0 m := by
  rcases modes hn m ht with h|⟨_,h⟩|⟨he,_⟩|h
  · rw [h,h]
  · rw [h u hu,h 0 (by simp)]
  · exact (hm.ne he).elim
  · exact (hm.not_ge h.le).elim

theorem at_gap (hn : 2 ≤ n) (hu : ∑ i, u i = 0) (ht : 0 < t)
    {m : Fin n → ℤ} (hm : casimir m = gap n) :
    0 ≤ coefficient t m ∧ mode t u m = coefficient t m * cosine u := by
  rw [coefficient,if_pos hm]
  rcases modes hn m ht with h|⟨h,_⟩|⟨_,h⟩|h
  · simp [h]
  · exact ((gap_pos hn).ne (h.symm.trans hm)).elim
  · have hp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [h u hu,h 0 (by simp),cosine_zero,mul_div_cancel_right₀ _ hp.ne']
    exact ⟨by positivity,rfl⟩
  exact (h.ne hm.symm).elim

theorem sample (hn : 2 ≤ n) (t : ℝ) :
    ∃ i : Fin n, ∃ m : Fiber n i.val, 0 < coefficient t m.val := by
  have hp : 0 < n := by omega
  let b := step n 1
  let l := ∑ i, b i
  let c := -(l / n : ℤ)
  let v := fun i => b i + c
  have h₀ := Int.emod_nonneg l (by omega : (n:ℤ) ≠ 0)
  have h₁ := Int.emod_lt_of_pos l (show 0 < (n:ℤ) by omega)
  let i : Fin n := ⟨(l % n).toNat,by omega⟩
  have hsum : ∑ j, v j = (i.val:ℤ) := by
    have he : (i.val:ℤ) = l % n := Int.toNat_of_nonneg h₀
    simp only [v,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,he,c,
      mul_neg]
    change l + -((n:ℤ) * (l / n)) = l % n
    linarith only [Int.emod_add_mul_ediv l n]
  refine ⟨i,⟨v,hsum⟩,?_⟩
  have he : casimir (step n 1) = gap n :=
    (step_min hp Nat.one_pos (by omega : 1 < n)).2.mpr (Or.inl rfl)
  change 0 < coefficient t (fun i => step n 1 i + c)
  rw [coefficient,translate,if_pos he,shift_mode hp _ _ _ (by simp),
    step_mode hp (Or.inl rfl) _ (by simp),cosine_zero]
  positivity

end
end HeatKernel.FirstFoot.CommonRay
