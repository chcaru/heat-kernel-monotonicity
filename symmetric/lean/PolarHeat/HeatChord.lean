/-
A four-point inequality for the chordal distance from the heat resolution.
-/
import PolarHeat.SourceBand

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open MeasureTheory Metric
variable {X : Type} [MetricSpace X] {K : ℝ → X → X → ℝ}
    {a b x y : X} {r t s h B D : ℝ}


private lemma quad_inner {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (a x y b : E) :
    6 * ((inner ℂ b a).re + (inner ℂ b x).re + (inner ℂ b y).re) ≤
      ‖a‖^2 + ‖x‖^2 + ‖y‖^2 + 9*‖b‖^2 +
        2 * ((inner ℂ a x).re + (inner ℂ a y).re + (inner ℂ x y).re) := by
  have hp := sq_nonneg ‖(3:ℂ) • b - (a+x+y)‖
  rw [norm_sub_sq (𝕜 := ℂ),norm_add_sq (𝕜 := ℂ),norm_add_sq (𝕜 := ℂ)] at hp
  simp only [inner_smul_left,inner_add_right,inner_add_left,norm_smul,
    RCLike.re_to_complex] at hp
  norm_num [Complex.mul_re] at hp
  linarith

variable {ι : Type} {H : ι → Type} [∀ i, NormedAddCommGroup (H i)]
    [∀ i, InnerProductSpace ℂ (H i)]

omit [MetricSpace X] in
lemma Resolution.quad (p : Resolution K H) (ht : 0 < t) (a x y b : X) :
    6 * (K t b a + K t b x + K t b y) ≤ K t a a + K t x x + K t y y + 9*K t b b +
      2 * (K t a x + K t a y + K t x y) := by
  have hv := p.expansion t ht
  have hq := p.heat_trace ht
  refine hasSum_le ?_ ((((hv b a).add (hv b x)).add (hv b y)).mul_left 6)
    (((((hq a).add (hq x)).add (hq y)).add ((hq b).mul_left 9)).add
      ((((hv a x).add (hv a y)).add (hv x y)).mul_left 2))
  intro i
  simp only [← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right (quad_inner ..) (exp_pos _).le

namespace Walk

def chord (K : ℝ → X → X → ℝ) (t : ℝ) (a x y : X) :=
  4*t * (1-K t x y / K t a a)

omit [MetricSpace X] in
lemma chord_quad (p : Resolution K H) (ht : 0 < t) (hK : 0 < K t a a)
    (hc : ∀ z, K t z z = K t a a) (u v w b : X) :
    chord K t a u v + chord K t a u w + chord K t a v w ≤
      3 * (chord K t a b u + chord K t a b v + chord K t a b w) := by
  have he := p.quad ht u v w b
  rw [hc u,hc v,hc w,hc b] at he
  unfold chord
  field_simp
  linarith
end Walk
end
end PolarHeat
