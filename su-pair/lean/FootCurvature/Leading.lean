/-
First-order arithmetic in a tilted Laurent series. The constant
part is kept exact to allow cancellation before rescaling.
-/
import FootCurvature.Bounds

open Finset Filter Real
open scoped Topology

namespace HeatKernel.FirstFoot.FootCurvature
noncomputable section

open IntegerLaw Laurent Gaussian Wronskians Contour Sampling Terminal

variable {c v y a b u w : ℝ} {d r k : ℕ} {P Q : ℝ → Coeff}
variable {F G : ℝ → ℝ → ℝ} {A B : ℝ → ℝ}

def factor (c : ℝ) (d : ℕ) (t : ℝ) := t^d * exp (-c*t)

theorem factor_zero (hc : 0 < c) (d : ℕ) :
    Tendsto (factor c d) atTop (𝓝 0) := by
  have h := (Fast.rate hc d).mul_const (exp (-c))
  rw [zero_mul] at h
  exact h.congr fun t => by rw [factor,mul_assoc,← exp_add]; congr 2; ring

def Lead (c : ℝ) (d : ℕ) (F : ℝ → ℝ → ℝ) (A : ℝ → ℝ) (b : ℝ) :=
  ∃ P : ℝ → Coeff, Bound P b ∧ ∀ᶠ t in atTop, ∀ x,
    F t x = A t + factor c d t * Wronskians.value 0 (P t) x

theorem value_product {p q : Coeff} (hp : Rapid p) (hq : Rapid q) (x : ℝ) :
    Wronskians.value 0 (conv p q) x = Wronskians.value 0 p x * Wronskians.value 0 q x := by
  simp only [Wronskians.value,series_mul hp hq,series_real,← Complex.ofReal_mul,Complex.ofReal_re]

theorem Lead.constant (c : ℝ) (d : ℕ) (A : ℝ → ℝ) :
    Lead c d (fun t _ => A t) A 0 := by
  refine ⟨_,Bound.zero,Eventually.of_forall fun t x => ?_⟩
  simp [Wronskians.value,series_real,totalSum,stretch]

theorem Lead.add (hf : Lead c d F A b) (hg : Lead c d G B w) :
    Lead c d (fun t x => F t x + G t x) (fun t => A t + B t) (b+w) := by
  obtain ⟨P,hp,hf⟩ := hf
  obtain ⟨Q,hq,hg⟩ := hg
  refine ⟨_,hp.add hq,?_⟩
  filter_upwards [hf,hg,hp.regular,hq.regular] with t ht hs hl hr
  intro x
  rw [ht,hs,Radial.add_value hl hr]
  ring

theorem Lead.scalar (hf : Lead c d F A b) (hu : Tendsto B atTop (𝓝 u)) :
    Lead c d (fun t x => B t * F t x) (fun t => B t * A t) (u*b) := by
  obtain ⟨P,hp,hf⟩ := hf
  refine ⟨_,hp.scale hu,?_⟩
  filter_upwards [hf] with t ht
  intro x
  rw [ht,value_scale]
  ring

theorem Lead.smul (hf : Lead c d F A b) (u : ℝ) :
    Lead c d (fun t x => u * F t x) (fun t => u*A t) (u*b) :=
  hf.scalar tendsto_const_nhds

theorem Lead.mul (hf : Lead c d F A b) (hg : Lead c d G B w)
    (hc : 0 < c) (ha : Tendsto A atTop (𝓝 a)) (hu : Tendsto B atTop (𝓝 u)) :
    Lead c d (fun t x => F t x * G t x) (fun t => A t * B t) (u*b+a*w) := by
  obtain ⟨P,hp,hf⟩ := hf
  obtain ⟨Q,hq,hg⟩ := hg
  have hz := factor_zero hc d
  have h := ((hp.scale hu).add (hq.scale ha)).add (hp.remainder hq hz)
  rw [add_zero] at h
  refine ⟨_,h,?_⟩
  filter_upwards [hf,hg,hp.regular,hq.regular] with t ht hs hl hr
  intro x
  have hl' := rapid_smul hl (B t)
  have hr' := rapid_smul hr (A t)
  rw [ht,hs,Radial.add_value (rapid_add hl' hr') (rapid_smul (rapid_conv hl hr) _),
    Radial.add_value hl' hr',value_scale,value_scale,value_scale,value_product hl hr]
  ring

end
end HeatKernel.FirstFoot.FootCurvature
