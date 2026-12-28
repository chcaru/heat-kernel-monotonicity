/-
Termwise spatial and time derivatives of the free heat series. These estimates work at the reflection lines.
-/
import ClassicalGroups.ModeBound

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Triangle
noncomputable section

open Turns Wronskians Weyl SmallRanks

variable {t : ℝ}

variable {ι : Type} {u v : ι → ℝ} {c : ι → ℂ}

def times (c : ι → ℂ) (u : ι → ℝ) := fun i => c i * (Complex.I * u i)

theorem Fast.x (h : Fast c u v) : Fast (times c u) u v :=
  h.derivative _ (fun _ => Or.inl rfl)

theorem Fast.y (h : Fast c u v) : Fast (times c v) u v :=
  h.derivative _ (fun _ => Or.inr rfl)

theorem Fast.horiz (h : Fast c u v) (ht : 0 < t) (x y : ℝ) :
    HasDerivAt (fun s => modes c u v t s y) (modes (times c u) u v t x y) x :=
  hasDerivAt_tsum (g := fun i s => (tone (c i) (u i) (v i) t s y).re)
    (g' := fun i s => (tone (times c u i) (u i) (v i) t s y).re)
    (h.x _ ht) (fun _ _ => MatrixHeat.re_deriv (tone_x _ _ _ _ _ _))
    (fun _ _ => tone_bound _ _ _ _ _ _) (h.sum ht x y) x

theorem Fast.vert (h : Fast c u v) (ht : 0 < t) (x y : ℝ) :
    HasDerivAt (modes c u v t x) (modes (times c v) u v t x y) y :=
  hasDerivAt_tsum (g := fun i s => (tone (c i) (u i) (v i) t x s).re)
    (g' := fun i s => (tone (times c v i) (u i) (v i) t x s).re)
    (h.y _ ht) (fun _ _ => MatrixHeat.re_deriv (tone_y _ _ _ _ _ _))
    (fun _ _ => tone_bound _ _ _ _ _ _) (h.sum ht x y) y

theorem Fast.hdx (h : Fast c u v) (ht : 0 < t) :
    dx (modes c u v) t = modes (times c u) u v t :=
  funext fun x => funext fun y => (h.horiz ht x y).deriv

theorem Fast.hdy (h : Fast c u v) (ht : 0 < t) :
    dy (modes c u v) t = modes (times c v) u v t :=
  funext fun x => funext fun y => (h.vert ht x y).deriv

theorem Fast.heat (h : Fast c u v) (ht : 0 < t) (x y : ℝ) :
    HasDerivAt (fun s => modes c u v s x y) (diffusion (modes c u v) t x y) t := by
  let g := fun i s => (tone (c i) (u i) (v i) s x y).re
  let g' := fun i s => -SmallRanks.freq (u i) (v i) * g i s
  have hd : ∀ i, ∀ s ∈ Set.Ioi (t/2), HasDerivAt (g i) (g' i s) s := by
    intro i s _
    simpa only [neg_mul,Complex.neg_re,Complex.re_ofReal_mul,g,g'] using
      MatrixHeat.re_deriv (tone_t (c i) (u i) (v i) s x y)
  have hb (i) (s : ℝ) (hs : s ∈ Set.Ioi (t/2)) :
      ‖g' i s‖ ≤ ‖c i‖ * exp (-(t/2)*SmallRanks.freq (u i) (v i)) *
        SmallRanks.freq (u i) (v i) := by
    have hp := freq_nn (u i) (v i)
    rw [show g' i s = _ from rfl,norm_mul,norm_neg,Real.norm_eq_abs,abs_of_nonneg hp,mul_comm]
    exact mul_le_mul_of_nonneg_right ((tone_bound _ _ _ _ _ _).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (le_of_lt hs)) hp)) (norm_nonneg _))) hp
  have hs : t ∈ Set.Ioi (t/2) := half_lt_self ht
  apply (hasDerivAt_tsum_of_isPreconnected (h.moment (half_pos ht))
    isOpen_Ioi isPreconnected_Ioi hd hb hs (h.sum ht x y) hs).congr_deriv
  have hx := (h.x.x.sum ht x y).div_const 2
  have hy := (h.y.y.sum ht x y).div_const 6
  have he : dx (dx (modes c u v)) t x y = modes (times (times c u) u) u v t x y := by
    change deriv (fun r => dx (modes c u v) t r y) x = _
    rw [h.hdx ht]
    exact (h.x.horiz ht x y).deriv
  have hf : dy (dy (modes c u v)) t x y = modes (times (times c v) v) u v t x y := by
    change deriv (dy (modes c u v) t x) y = _
    rw [h.hdy ht]
    exact (h.y.vert ht x y).deriv
  rw [diffusion,he,hf,modes,modes,← tsum_div_const,← tsum_div_const,← hx.tsum_add hy]
  refine tsum_congr fun i => ?_
  simp only [times,tone_twice,g',g,SmallRanks.freq]
  ring
end
end HeatKernel.FirstFoot.Triangle
