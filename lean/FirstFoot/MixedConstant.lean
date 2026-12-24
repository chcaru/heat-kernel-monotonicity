/-
Take the constant coefficient in the difference of the two heat equations.
-/
import FirstFoot.MixedDifferentiate

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Mixed

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {m : ℕ} {c y : ℝ} {p b u v d : Coeff}

def terms (p b : Coeff) (y : ℝ) := p + D b + y • b

theorem combined_zero {P P₁ B B₁ B₂ U V F : ℝ → ℝ}
    (hd : Expansion c F d) (hp : Expansion c P p) (h₁ : Expansion c P₁ (D p))
    (hb : Expansion c B b) (hk : Expansion c B₁ (D b)) (hl : Expansion c B₂ (D (D b)))
    (hu : Expansion c U u) (hv : Expansion c V v)
    (hp0 : p 0 = 1) (hb0 : b 0 = 0)
    (he : ∀ x, combine y (F x) (P x) (P₁ x) (B x) (B₁ x) (B₂ x) (U x)
      (deriv U x) (V x) = 0) :
    d 0 + 2*y + 2*ct u (terms p b y) +
      (ct u (conv u b) + ct u (D b)) - ct v b = 0 := by
  have h := hd.plus (((hb.scale (y^2)).plus (hk.scale (2*y))).plus hl)
  have h' := h.plus (((hp.scale y).plus h₁).scale 2)
  have hn := h'.plus ((hu.scale 2).mul ((hp.plus hk).plus (hb.scale y)))
  have hr := ((hn.plus (hu.mul (hu.mul hb))).sub (hu.derivative.mul hb)).sub (hv.mul hb)
  have hz := hr.vanishing (Eventually.of_forall he)
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hp0,hb0,smul_conv,
    show D p 0 = 0 by simp [D],show D b 0 = 0 by simp [D],show D (D b) 0 = 0 by simp [D]] at hz
  unfold ct terms
  have hi := ct_integration hu hb
  unfold ct at hi
  linarith only [hz,hi]

theorem combine_ct (hm : 0 < m) {t : ℝ} (ht : 0 < t) (hn : (A m ht c).f y 0 ≠ 0)
    (hq : ∀ x, (lower m).eval t x ≠ 0)
    (hu : Expansion c (U m t) u) (hv : Expansion c (V m t) v) :
    delta m t c y 0 + 2*y +
      2*ct u (terms (twist (P m ht c y)) (twist (B m ht c y)) y) +
      (ct u (conv u (twist (B m ht c y))) + ct u (D (twist (B m ht c y)))) -
      ct v (twist (B m ht c y)) = 0 := by
  have hp := rapid_P m ht c y
  have hb := rapid_B m ht c y
  have hz := Expansion.entire c (show Rapid (delta m t c y) from change_rapid _ _ _)
  have hp₁ := Expansion.entire c (rapid_D hp)
  have hb₁ := Expansion.entire c (rapid_D hb)
  have hb₂ := Expansion.entire c (rapid_D (rapid_D hb))
  rw [← D_twist] at hp₁ hb₁
  rw [← D_twist,← D_twist] at hb₂
  have he := combined_zero hz (Expansion.entire c hp) hp₁ (Expansion.entire c hb) hb₁ hb₂
    hu hv (by simp [twist,P_zero ht hn]) (by simp [twist,B_zero])
    (fun x => equation hm ht hn (hq x))
  simpa only [show twist (delta m t c y) 0 = delta m t c y 0 by simp [twist]] using he

end Mixed

end
end HeatKernel.FirstFoot
