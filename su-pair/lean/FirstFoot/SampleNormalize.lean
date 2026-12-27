/-
Normalization of the last two Laurent modes.
-/
import FirstFoot.SampleModes

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Sampling

open IntegerLaw Laurent Contour RayCount

open Set MeasureTheory

def affine (p : IntegerLaw) (a b : ℝ) (i : ℤ) := a*p.mass i + b*p.mass (i+1)

theorem affine_sum (p : IntegerLaw) (a b : ℝ) : Summable (affine p a b) :=
  (p.probability.summable.mul_left a).add
    (((Equiv.addRight (1:ℤ)).summable_iff.mpr p.probability.summable).mul_left b)

theorem affine_eval (p : IntegerLaw) (hp : Rapid p.mass) (a b c : ℝ) (z : ℂ) :
    series c (affine p a b) z =
      ((a:ℂ) + (b:ℂ) * Complex.exp (c-z)) * series c p.mass z := by
  have h := term_sum hp c z
  have hs := (Equiv.addRight (1:ℤ)).hasSum_iff.mpr h
  rw [add_mul]
  refine HasSum.tsum_eq (((h.mul_left (a:ℂ)).add
    (hs.mul_left ((b:ℂ)*Complex.exp (c-z)))).congr_fun fun i => ?_)
  simp only [Function.comp_apply,show (Equiv.addRight (1:ℤ)) i = i+1 from rfl,
    term,affine,Complex.ofReal_add,Complex.ofReal_mul,Int.cast_add,Int.cast_one]
  rw [show ((i:ℂ)+1)*(z-c) = (i:ℂ)*(z-c) + (z-c) by ring,Complex.exp_add,
    show (c:ℂ)-z = -(z-c) by ring,Complex.exp_neg]
  field_simp

def Centered (c : ℝ) (F : ℂ → ℂ) := (∫ t in Ioo 0 π, (F (pt c t)).re) = 0

theorem centered_series {f : ℤ → ℝ} (hf : Summable f) (c : ℝ) :
    Centered c (series c f) ↔ f 0 = 0 := by
  have he : stretch (c-c) f = f := by funext i; simp [stretch]
  unfold Centered
  simp only [expand,he,average hf,mul_eq_zero,pi_ne_zero,or_false]

variable {U : ℤ → ℝ} {c : ℝ} {F : ℂ → ℂ}

theorem real_coeff (h : Tails U) (ha : ∀ x : ℝ, (F x).im = 0)
    {A B : ℂ} (he : ∀ z, F z = (A+B*Complex.exp (-z))*canon h c z) :
    ∃ a b : ℝ, F = series c (affine (h.law c) a b) := by
  have hh (x : ℝ) : A.im + B.im * exp (-x) = 0 := by
    have ht := ha x
    rw [he,canon_real,← Complex.ofReal_neg,← Complex.ofReal_exp] at ht
    simp only [Complex.mul_im,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,zero_add] at ht
    exact (mul_eq_zero.mp ht).resolve_right (radial_pos h _ _).ne'
  have hz := hh 0
  simp only [neg_zero,exp_zero,mul_one] at hz
  have hB : B.im = 0 := by
    have ht : B.im * (exp (-1) - 1) = 0 := by linarith only [hz,hh 1]
    exact (mul_eq_zero.mp ht).resolve_right
      (sub_ne_zero.mpr (exp_lt_one_iff.mpr (by norm_num)).ne)
  have hA : A.im = 0 := by linarith only [hz,hB]
  have hA' : (A.re:ℂ) = A := by apply Complex.ext <;> simp [hA]
  have hB' : (B.re:ℂ) = B := by apply Complex.ext <;> simp [hB]
  refine ⟨A.re,B.re*exp (-c),funext fun z => ?_⟩
  rw [he,affine_eval _ (law_rapid h c),Complex.ofReal_mul,hA',hB',Complex.ofReal_exp,
    mul_assoc B,← Complex.exp_add,Complex.ofReal_neg,show -(c:ℂ)+(c-z) = -z by ring]
  rfl

theorem normalize (h : Tails U) (hs : StrictMono U) {x : ℝ} (hx : Inside U x)
    (hc : Centered c F) (hp : 0 < (F (pt x π)).re)
    {a b : ℝ} (he : F = series c (affine (h.law c) a b)) : Splits U c F := by
  rw [he] at hc hp
  have hz := (centered_series (affine_sum _ _ _) _).mp hc
  rw [affine,zero_add] at hz
  have hb : b = -(a*ratio (h.law c)) := by
    rw [ratio,← mul_div_assoc,← neg_div,eq_div_iff (h.one c).ne']
    linarith only [hz]
  rw [affine_eval _ (law_rapid h c)] at hp
  change 0 < ((_ + _ * Complex.exp _) * canon h c (pt x π)).re at hp
  have hf : Complex.exp ((c:ℂ)-pt x π) = -((exp (c-x):ℝ):ℂ) := by
    rw [show (c:ℂ)-pt x π = ((c-x:ℝ):ℂ) + -((π:ℂ)*Complex.I) by simp [pt]; ring,
      Complex.exp_add,Complex.exp_neg,Complex.exp_pi_mul_I,inv_neg_one,← Complex.ofReal_exp]
    ring
  rw [hf,Complex.mul_re,canon_im,mul_zero,sub_zero] at hp
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.mul_re,
    Complex.ofReal_im,zero_mul,sub_zero,mul_neg,← sub_eq_add_neg] at hp
  have ha : 0 < a := by
    have hi := pos_of_mul_pos_left hp (canon_pos h hs hx.1 hx.2 c).le
    rw [hb,neg_mul,sub_neg_eq_add,mul_assoc,← mul_one_add] at hi
    have hr : 0 < ratio (h.law c) := div_pos (h.active c).mass_zero (h.one c)
    exact pos_of_mul_pos_left hi (by positivity)
  refine ⟨h,a,ha,fun z => ?_⟩
  rw [he,series,series,← tsum_mul_left]
  refine tsum_congr fun i => ?_
  simp only [term,affine,diff,hb,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_add,
    Complex.ofReal_neg]
  ring

end Sampling

end
end HeatKernel.FirstFoot
