/-
The derivative of a spherical angle is bounded by speed. Shrinking
the real coordinate before taking arccos avoids both endpoint poles.
-/
import FirstFoot.TangentTrace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

open Finset Complex Filter Real
open scoped ComplexConjugate Topology

namespace HeatKernel.FirstFoot.Turns
noncomputable section

variable {n : ℕ} {s ρ : ℝ} {x v : Fin n → ℂ}

def energy (v : Fin n → ℂ) : ℝ := ∑ i, Complex.normSq (v i)

theorem energy_nonneg (v : Fin n → ℂ) : 0 ≤ energy v :=
  sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem coord_le (v : Fin n → ℂ) (j : Fin n) : (v j).re^2 ≤ energy v := by
  refine le_trans ?_ (single_le_sum (s := univ)
    (f := fun i => Complex.normSq (v i)) (fun _ _ => Complex.normSq_nonneg _) (mem_univ j))
  rw [Complex.normSq_apply,sq]
  exact le_add_of_nonneg_right (mul_self_nonneg _)

theorem dre {f : ℝ → ℂ} {w : ℂ} (h : HasDerivAt f w s) :
    HasDerivAt (fun r => (f r).re) w.re s :=
  reCLM.hasFDerivAt.comp_hasDerivAt s h

theorem dimag {f : ℝ → ℂ} {w : ℂ} (h : HasDerivAt f w s) :
    HasDerivAt (fun r => (f r).im) w.im s :=
  imCLM.hasFDerivAt.comp_hasDerivAt s h

theorem dsq {f : ℝ → ℂ} {w : ℂ} (h : HasDerivAt f w s) :
    HasDerivAt (fun r => Complex.normSq (f r)) (2 * (conj (f s) * w).re) s := by
  simp only [Complex.normSq_apply]
  convert! ((dre h).mul (dre h)).add ((dimag h).mul (dimag h)) using 1
  simp only [mul_re,conj_re,conj_im]
  ring

theorem tangent {f : ℝ → Fin n → ℂ}
    (h : ∀ i, HasDerivAt (fun r => f r i) (v i) s)
    (hu : ∀ᶠ r in 𝓝 s, energy (f r) = 1) :
    ∑ i, (conj (f s i) * v i).re = 0 := by
  have hd := HasDerivAt.fun_sum (u := univ) fun i _ => dsq (h i)
  have he := hd.unique ((hasDerivAt_const s (1:ℝ)).congr_of_eventuallyEq hu)
  rw [← mul_sum] at he
  linarith

theorem energy_add (hx : energy x = 1) (ht : ∑ i, (conj (x i) * v i).re = 0) (a b : ℝ) :
    energy (fun i => (a:ℂ) * x i + (b:ℂ) * v i) = a^2 + b^2 * energy v := by
  calc
    _ = ∑ i, (a^2 * Complex.normSq (x i) + b^2 * Complex.normSq (v i) +
        (2*a*b) * (conj (x i) * v i).re) := by
      apply sum_congr rfl
      intro i _
      simp [Complex.normSq_apply,mul_re,mul_im]
      ring
    _ = _ := by
      simp only [sum_add_distrib,← mul_sum,ht,mul_zero,add_zero]
      change a^2 * energy x + b^2 * energy v = _
      rw [hx,mul_one]

theorem coordinate_bessel (hx : energy x = 1) (ht : ∑ i, (conj (x i) * v i).re = 0)
    (j : Fin n) : energy v * (x j).re^2 + (v j).re^2 ≤ energy v := by
  let a := energy v * (x j).re
  let b := (v j).re
  have hc := coord_le (fun i => (a:ℂ) * x i + (b:ℂ) * v i) j
  rw [energy_add hx ht a b] at hc
  simp only [add_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,a,b] at hc
  by_contra! hgt
  have h := mul_pos (lt_of_le_of_lt (energy_nonneg v) hgt) (sub_pos.mpr hgt)
  nlinarith only [h,hc]

/-- An angular derivative and its squared bound, including at both poles. -/
theorem dangle {f : ℝ → Fin n → ℂ}
    (h : ∀ i, HasDerivAt (fun r => f r i) (v i) s)
    (hu : ∀ᶠ r in 𝓝 s, energy (f r) = 1) (hr : 0 < ρ) (hr' : ρ < 1)
    (j : Fin n) :
    ∃ w, HasDerivAt (fun r => Real.arccos (ρ * (f r j).re)) w s ∧ w^2 ≤ energy v := by
  let p := (f s j).re
  let d := (v j).re
  have hx := hu.self_of_nhds
  have hp : p^2 ≤ 1 := (coord_le (f s) j).trans hx.le
  have hs : ρ^2 < 1 := by nlinarith
  have hh : (ρ*p)^2 < 1 := by
    rw [mul_pow]
    exact (mul_le_of_le_one_right (sq_nonneg _) hp).trans_lt hs
  have ha : 0 < 1-(ρ*p)^2 := sub_pos.mpr hh
  have h1 : ρ*p ≠ -1 := by intro he; rw [he] at hh; norm_num at hh
  have h2 : ρ*p ≠ 1 := by intro he; rw [he] at hh; norm_num at hh
  refine ⟨_,(hasDerivAt_arccos h1 h2).comp s (h := fun r => ρ * (f r j).re)
    (h₂ := Real.arccos) ((dre (h j)).const_mul ρ),?_⟩
  change (-(1/√(1-(ρ*p)^2)) * (ρ*d))^2 ≤ energy v
  rw [mul_pow,neg_sq,div_pow,one_pow,Real.sq_sqrt ha.le,one_div,inv_mul_eq_div]
  apply (div_le_iff₀ ha).mpr
  have he : energy v * p^2 + d^2 ≤ energy v := coordinate_bessel hx (tangent h hu) j
  nlinarith only [mul_le_mul_of_nonneg_left he (sq_nonneg ρ),
    mul_le_mul_of_nonneg_right hs.le (energy_nonneg v)]

end
end HeatKernel.FirstFoot.Turns
