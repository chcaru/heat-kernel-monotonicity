/-
A product certificate gives the real boundary data and the two families of directed rays.
-/
import FirstFoot.RayAxis
import FirstFoot.RayRise

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace RayCount

open IntegerLaw Laurent Contour

/-- The central coefficient fixes the positive root, so it is not supplied separately. -/
structure Splits (U : ℤ → ℝ) (c : ℝ) (F : ℂ → ℂ) : Prop where
  tails : Tails U
  eqn : ∃ a : ℝ, 0 < a ∧ ∀ z, F z =
    a * series c (diff (tails.law c) (ratio (tails.law c))) z

variable {X U B : ℤ → ℝ} {c T : ℝ} {n : ℕ} {F : ℂ → ℂ}

theorem from_coefficients (h : Tails U) {b : ℝ} (hb : 0 < b)
    (he : -twist B = b • diff (h.law c) (ratio (h.law c))) :
    Splits U c (field c B) := by
  refine ⟨h,b,hb,fun z => ?_⟩
  rw [field,series,series,← tsum_mul_left,← tsum_neg]
  refine tsum_congr fun k => ?_
  have hk := congrFun he k
  simp only [Pi.neg_apply,Pi.smul_apply,smul_eq_mul] at hk
  rw [term,term,← neg_mul,← Complex.ofReal_neg,hk,Complex.ofReal_mul,mul_assoc]

namespace Splits

variable (h : Splits U c F)

def d := root (h.tails.law c) c

include h

theorem eval (x t : ℝ) :
    ∃ a : ℝ, 0 < a ∧ F (pt x t) = a *
      (factor (h.d-x) t * fourier (h.tails.law x).mass t) := by
  obtain ⟨a,ha,he⟩ := h.eqn
  obtain ⟨b,hb,hf⟩ := eval_at (h.tails.swap x c) h.d t
  have hs : exp (h.d-c) = ratio (h.tails.law c) :=
    coeff_root (h.tails.active c).mass_zero (h.tails.one c) c
  rw [hs] at hf
  exact ⟨a*b,mul_pos ha hb,by rw [he,hf,Complex.ofReal_mul,mul_assoc]⟩

theorem bottom (x : ℝ) (hx : (F x).re = 0) : x = h.d := by
  obtain ⟨b,hb,he⟩ := h.eval x 0
  rw [Contour.base,zero_angle,mul_one] at he
  rw [he] at hx
  simp only [factor,tone,mul_zero,Contour.base,Complex.ofReal_zero,Complex.exp_zero,mul_one,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.sub_re,
    Complex.one_re] at hx
  have hh := sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hb.ne')
  exact (sub_eq_zero.mp (exp_injective (hh.symm.trans exp_zero.symm))).symm

theorem top_sign {x : ℝ} (a : Beside U x) :
    ∃ b : ℝ, 0 < b ∧ (F (pt x π)).re = b*cos (landing U x) := by
  obtain ⟨b,hb,he⟩ := h.eval x π
  obtain ⟨r,hr⟩ := a.faces h.tails
  refine ⟨b*(1+exp (h.d-x))*r,mul_pos (mul_pos hb (by positivity)) hr.pos,?_⟩
  rw [he,edge_factor]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    (transform _ _).1,hr.re]
  ring

theorem anchor (hs : StrictMono U) : Anchor F (lift U h.d) (U 1) := by
  constructor
  · intro y hy
    obtain ⟨x,hx,hx'⟩ := exists_between (max_lt hy (hs (by decide : (0:ℤ)<1)))
    have ha : Beside U x :=
      ⟨hs,(max_lt_iff.mp hx).2,hx'.trans (hs (by decide : (1:ℤ)<2)),hx'.ne⟩
    obtain ⟨b,hb,he⟩ := h.top_sign ha
    refine ⟨x,(max_lt_iff.mp hx).1,?_,?_⟩
    · simpa [he,landing,hx'] using hb
    simpa only [landing,if_pos hx'] using ha.lift_top h.tails h.d
  intro y hy
  obtain ⟨x,hx,hx'⟩ := exists_between (lt_min hy (hs (by decide : (1:ℤ)<2)))
  have ha : Beside U x :=
    ⟨hs,(hs (by decide : (0:ℤ)<1)).trans hx,(lt_min_iff.mp hx').2,hx.ne'⟩
  obtain ⟨b,hb,he⟩ := h.top_sign ha
  refine ⟨x,(lt_min_iff.mp hx').1,?_,?_⟩
  · simp [he,landing,hx.not_gt,hb]
  have hu := (ha.lift_top h.tails h.d).sub_const π
  rw [landing,if_neg hx.not_gt,sub_self] at hu
  exact hu

theorem bounded_lift {b : ℝ} (hb : ∀ i, U i ≤ U (i-1)+b) : Lift F (lift U h.d) := by
  refine ⟨?_,fun x _ ht => lift_cont h.tails h.d x ht,?_,?_,?_⟩
  · intro x t ht
    obtain ⟨a,ha,he⟩ := h.eval x t
    obtain ⟨v,hv,hu⟩ := factor_polar ht (h.d-x)
    obtain ⟨w,hw,hw'⟩ := polar (h.tails.faces x ht)
    have eq : F (pt x t) = ((a*v*w:ℝ):ℂ)*cis (lift U h.d x t) := by
      rw [he,hu,hw']
      simp only [cis,lift,Complex.ofReal_add,Complex.ofReal_mul,add_mul,Complex.exp_add]
      ring
    exact ⟨a*v*w,by positivity,by simp [eq,cis,Complex.exp_re],
      by simp [eq,cis,Complex.exp_im]⟩
  · intro t ht
    obtain ⟨x,_,hx,_⟩ := h.tails.span hb h.d ht 0
    obtain ⟨_,y,_,hy⟩ := h.tails.span hb h.d ht π
    exact ⟨x,y,hx,hy⟩
  · intro t ht
    simpa [edge,d] using h.tails.directed ht c 0
  intro t ht
  simpa [edge,d] using h.tails.directed ht c 1

theorem ordered_lift (hg : Gaps X U) (hr : OrderedLift n T X) (ht : 0 < T) :
    Lift F (lift U h.d) := by
  refine h.bounded_lift (b := 4*T) fun i => ?_
  have hn := hr.degree_pos ht
  have he := hr.strict.monotone (show i ≤ i-1-1+n+n by omega)
  rw [hr.shift,hr.shift] at he
  linarith only [he,(hg i).2,(hg (i-1)).1]

theorem full_lift (hg : Gaps X U) (hr : PeriodRow n T X) : Lift F (lift U h.d) :=
  h.bounded_lift (hg.width hr)

end Splits

end RayCount

end
end HeatKernel.FirstFoot
