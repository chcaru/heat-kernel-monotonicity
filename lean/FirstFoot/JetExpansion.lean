/-
Uniqueness of the jet determined by the row on either real ray.
-/
import FirstFoot.JetSpatial

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Jets

open IntegerLaw Laurent Contour RayCount Sampling

def seriesJet (x : ℝ) (f : ℤ → ℝ) (y : ℝ) : Jet :=
  ⟨(series x f y).re, (series x (D f) y).re, (series x (D (D f)) y).re,
    (series x (D (D (D f))) y).re, (series x (D (D (D (D f)))) y).re⟩

theorem series_spatial {f : ℤ → ℝ} (hf : Rapid f) (x : ℝ) : Spatial (seriesJet x f) := by
  have hd {g : ℤ → ℝ} (h : Rapid g) (y : ℝ) :=
    (differentiated h (rapid_D h) x (y:ℂ)).real_of_complex
  exact ⟨hd hf,hd (rapid_D hf),hd (rapid_D (rapid_D hf)),hd (rapid_D (rapid_D (rapid_D hf)))⟩

theorem series_center (x : ℝ) (f : ℤ → ℝ) : seriesJet x f x = moments f := by
  simp only [seriesJet,center,Complex.ofReal_re,moments]

variable {X : ℤ → ℝ} {S θ : ℝ} {P : ℝ → Jet} {h : Tails X}

def Expansion (h : Tails X) (S θ : ℝ) (P : ℝ → Jet) :=
  ∃ b : ℝ, b ≠ 0 ∧ ∀ y, (P y).a = b*exp ((S+1)*y) * (canon h 0 (pt y θ)).re

theorem change_center (x y θ : ℝ) (h : Tails X) :
    (canon h 0 (pt y θ)).re = radial h 0 x * (canon h x (pt y θ)).re := by
  rw [canon_eval,canon_eval,Complex.re_ofReal_mul,Complex.re_ofReal_mul,← mul_assoc]
  have hn : 0 < (h.law x).mass 0 := (h.active x).mass_zero
  unfold radial
  rw [div_mul_div_cancel₀ hn.ne']

theorem Expansion.jet (e : Expansion h S θ P) (hs : Spatial P) (x : ℝ) {f : ℤ → ℝ}
    (hf : Rapid f) (he : ∀ y : ℝ, series x f y = canon h x (pt y θ)) :
    ∃ b, b ≠ 0 ∧ P x = (Jet.exponential b (S+1)).mul (moments f) := by
  obtain ⟨b,hb,hp⟩ := e
  have hid := hs.unique ((Spatial.exponential (b*radial h 0 x) (S+1)).mul
    (series_spatial hf x)) (fun y => by
      dsimp only [Jet.mul,Jet.exponential,seriesJet]
      rw [hp,he,change_center x y θ h]
      ring)
  simp only [hid,series_center]
  exact ⟨_,mul_ne_zero (mul_ne_zero hb (radial_pos h 0 x).ne') (exp_pos _).ne',rfl⟩

theorem Expansion.root (e : Expansion h S π P) (hs : Spatial P) (i : ℤ) :
    AtRoot h S i (P (X i)) :=
  e.jet hs (X i) (rapid_twist (law_rapid h (X i))) (fun y => series_twist _ _ y)

theorem Expansion.value (e : Expansion h S 0 P) (hs : Spatial P) (x : ℝ) :
    AtValue h S x (P x) :=
  e.jet hs x (law_rapid h x) (fun y => by rw [Contour.base]; rfl)

end Jets

end
end HeatKernel.FirstFoot
