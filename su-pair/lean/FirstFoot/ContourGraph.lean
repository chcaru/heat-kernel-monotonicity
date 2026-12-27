/-
Compute the density on a real graph. No derivatives at its ends are required.
-/
import FirstFoot.ContourCalculus
import FirstFoot.ContourPole

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section


open Set MeasureTheory
open scoped Interval

namespace Contour

structure Graph (J F : ℂ → ℂ) (x : ℝ → ℝ) : Prop where
  deriv : ∀ z, HasDerivAt J (F z) z
  real : ∀ z : ℂ, z.im = 0 ∨ z.im = π → (F z).im = 0
  cont : ContinuousOn x (Icc 0 π)
  diff : ∀ t ∈ Ioo 0 π, DifferentiableAt ℝ x t
  level : ∀ t ∈ Ioo 0 π, (J (pt (x t) t)).im = 0
  up : ∀ t ∈ Ioo 0 π, 0 < (F (pt (x t) t)).im

def speed (v : ℂ) := (v.re^2+v.im^2)/v.im

theorem speed_pos {v : ℂ} (hv : 0 < v.im) : 0 < speed v := by
  unfold speed
  positivity

theorem resolve {u : ℝ} {v : ℂ} (h : v.re+v.im*u = 0) (hp : 0 < v.im) (w : ℂ) :
    (v*w).re+(v*w).im*u = -w.im*speed v := by
  rw [Complex.mul_re,Complex.mul_im,speed]
  field_simp
  linear_combination (w.re*v.im + w.im*v.re) * h

def density (F : ℂ → ℂ) (x : ℝ → ℝ) (t : ℝ) :=
  sin t/2 * speed (F (pt (x t) t)) / π

def value (F : ℂ → ℂ) (x : ℝ → ℝ) (b t : ℝ) :=
  (primitive (tested F b) (pt (x t) t)).im / π

namespace Graph

variable {J F : ℂ → ℂ} {x : ℝ → ℝ} (G : Graph J F x)
include G

theorem entire : Differentiable ℂ F := by
  have h : Differentiable ℂ J := fun z => (G.deriv z).differentiableAt
  rw [show F = _root_.deriv J by funext z; exact (G.deriv z).deriv.symm]
  exact h.deriv

theorem positive {t : ℝ} (ht : t ∈ Ioo 0 π) : 0 < density F x t :=
  div_pos (mul_pos (half_pos (sin_pos_of_pos_of_lt_pi ht.1 ht.2))
    (speed_pos (G.up _ ht))) pi_pos

theorem tangent {t : ℝ} (ht : t ∈ Ioo 0 π) :
    (F (pt (x t) t)).re + (F (pt (x t) t)).im * _root_.deriv x t = 0 := by
  have hd := along (G.deriv _) (G.diff _ ht).hasDerivAt
  exact hd.unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) G.level))

theorem value_deriv (b : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 π) :
    HasDerivAt (value F x b) (density F x t * Circle.k (cos t) (b-x t)) t := by
  have hd := (along (tested_deriv G.entire (b := b) (Ioo_subset_Icc_self ht)
    (fun he => (ht.2.ne he).elim)) (G.diff _ ht).hasDerivAt).div_const π
  simp only [tested,resolve (G.tangent ht) (G.up _ ht),phi_im] at hd
  convert hd using 1 <;> try rfl
  unfold density
  ring

theorem value_cont {b : ℝ} (htop : x π ≠ b) :
    ContinuousOn (value F x b) (Icc 0 π) := by
  intro t ht
  have ha : ContinuousWithinAt (fun v => pt (x v) v) (Icc 0 π) t :=
    ((G.cont t ht).ofReal).add (continuousWithinAt_id.ofReal.mul_const _)
  have he := (tested_deriv G.entire (x := x t) (b := b) ht
    (fun he => he.symm ▸ htop)).continuousAt.comp_continuousWithinAt
      (f := fun v => pt (x v) v) ha
  exact (Complex.continuous_im.continuousAt.comp_continuousWithinAt he).div_const π

theorem value_integral {b : ℝ} (htop : x π ≠ b) :
    IntegrableOn (fun t => density F x t * Circle.k (cos t) (b-x t)) (Ioo 0 π) ∧
    (∫ t in Ioo 0 π, density F x t * Circle.k (cos t) (b-x t)) =
      value F x b π - value F x b 0 :=
  ftc (G.value_cont htop) (fun _ ht => G.value_deriv _ ht) fun _ ht =>
    (mul_pos (G.positive ht) ((Circle.valid_cos (Ioo_subset_Ico_self ht)).pos _)).le

end Graph

end Contour

end
end HeatKernel.FirstFoot
