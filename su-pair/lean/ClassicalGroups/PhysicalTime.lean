/-
Returning from the reciprocal parameter to the trace heat time.
-/
import ClassicalGroups.OnlyPeak

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.ShortTime
noncomputable section

open Wronskians Gaussian Lattice

variable {n : ℕ} {T t : ℝ} {z : ℂ}


abbrev F (b : Fin n) (t : ℝ) := Weyl.density t (Transitions.scalar b 1)

theorem flip_pos (ht : 0 < t) : 0 < π^2/t := by positivity

theorem flip_flip (t : ℝ) : π^2/(π^2/t) = t := div_div_cancel₀ (by positivity)

theorem invert (ht : 0 < t) :
    HasDerivAt (fun x => π^2/x) (-(π^2/t)/t) t := by
  exact ((hasDerivAt_const t (π^2)).div (hasDerivAt_id' t) ht.ne').congr_deriv
    (by field_simp;ring)

theorem value_pos (b : Fin n) (ht : 0 < t) : 0 < F b t :=
  MatrixHeat.density_pos (Fin.pos b) ht _

theorem derivative (b : Fin n) (ht : 0 < t) (p : Plateau n (π^2/t)) :
    deriv (F b) t = -(F b t/t)*score n (π^2/t) := by
  have h := ((Transitions.time_analytic p.hn b t ht).differentiableAt.hasDerivAt.log
    (value_pos b ht).ne')
  have he := (time_jet b p).comp t (invert ht)
  have hi : profile b ∘ (fun x => π^2/x) = fun x => log (F b x) := by
    ext x
    simp only [Function.comp_apply,profile,flip_flip,F]
  rw [hi] at he
  have ha : deriv (F b) t / F b t = score n (π^2/t) / (π^2/t) * (-(π^2/t)/t) :=
    h.unique he
  rw [(div_eq_iff (value_pos b ht).ne').mp ha]
  field_simp

theorem acceleration (h : Large n) (b : Fin n) (ht : 0 < t)
    (hs : start n < π^2/t) (hz : score n (π^2/t) = 0) :
    deriv (deriv (F b)) t < 0 := by
  obtain ⟨v,hv,h0⟩ := h.falling hs.le
  have ha : HasDerivAt (F b) (deriv (F b) t) t :=
    (Transitions.time_analytic h.plateau.hn b t ht).differentiableAt.hasDerivAt
  have hd := ((ha.div (hasDerivAt_id' t) ht.ne').neg).fun_mul (hv.comp t (invert ht))
  have e : deriv (F b) =ᶠ[𝓝 t] (fun r => -(F b r/r)*score n (π^2/r)) := by
    filter_upwards [lt_mem_nhds ht,(invert ht).continuousAt.eventually (lt_mem_nhds hs)]
      with r hr he
    exact derivative b hr (h.plateau.mono (le_of_lt he))
  rw [(hd.congr_of_eventuallyEq e).deriv]
  simp only [Function.comp_apply,hz,mul_zero,zero_add,Pi.neg_apply,Pi.div_apply]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos (value_pos b ht) ht))
    (mul_pos_of_neg_of_neg h0 (div_neg_of_neg_of_pos (neg_neg_of_pos (flip_pos ht)) ht))
end
end HeatKernel.FirstFoot.ShortTime
