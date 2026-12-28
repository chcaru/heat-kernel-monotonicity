/-
Insertion of C differentiates only the SU(n) numerator. All differentiated sums are normally convergent locally.
-/
import ClassicalGroups.FourierCells
import Mathlib.Analysis.Calculus.SmoothSeries

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Winding
noncomputable section

open Wronskians Gaussian ThetaRows Lattice RayCount Laurent Contour Sampling Transitions

variable {n : ℕ} {T t : ℝ} {X U : ℤ → ℝ}

open Weyl

theorem signal_deriv (p : ℕ) (t : ℝ) (k : ℤ) (m : Fin n → ℤ) :
    HasDerivAt (fun r => signal p r k m) (-signal (p+1) t k m) t := by
  have he := ((hasDerivAt_id' t).neg.mul_const (casimir m)).exp
  have hh := (((he.const_mul (Transitions.size m ^ 2)).div_const n.factorial).const_mul
    (casimir m ^ p)).ofReal_comp.mul_const (character (offset m) k)
  convert hh using 1 <;> first | rfl |
    (simp only [signal,tilted,Transitions.mass,Pi.neg_apply,pow_succ]; push_cast; ring)

theorem tilted_le (hn : 0 < n) {s : ℝ} (hst : s ≤ t) (p : ℕ) (m : Fin n → ℤ) :
    ‖tilted p t m‖ ≤ ‖tilted p s m‖ := by
  by_cases h : Transitions.size m = 0
  · simp [tilted,Transitions.mass,h]
  rw [tilted,tilted,norm_mul,norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (mass_nonneg _ _),
    abs_of_nonneg (mass_nonneg _ _)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hst) (casimir_lower hn h))) (sq_nonneg _)

theorem spectrum_deriv (hn : 0 < n) (ht : 0 < t) (p : ℕ) (k : ℤ) :
    HasDerivAt (fun r => spectrum n p r k) (-spectrum n (p+1) t k) t := by
  rw [spectrum,← tsum_neg]
  have hs : 0 < t/2 := by positivity
  have h : t ∈ Set.Ioi (t/2) := half_lt_self ht
  exact hasDerivAt_tsum_of_isPreconnected
    (g := fun m : Label n => fun r => signal p r k m.val)
    (g' := fun m r => -signal (p+1) r k m.val)
    (tilted_sum ⟨0,hn⟩ hs (p+1)).norm isOpen_Ioi isPreconnected_Ioi
    (fun m r _ => signal_deriv p r k _)
    (fun m r hr => by rw [norm_neg,signal_norm]; exact tilted_le hn (le_of_lt hr) _ _)
    h (signal_sum hn ht p k) h

theorem spectrum_one (b : Fin n) (ht : 0 < t) (k : ℤ) :
    spectrum n 1 t k = -((deriv (fun r => density r (scalar b k)) t:ℝ):ℂ) := by
  have h : HasDerivAt (fun r => (density r (scalar b k):ℂ)) (-spectrum n 1 t k) t := by
    apply (spectrum_deriv (Fin.pos b) ht 0 k).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with r hr
    exact (spectrum_zero b hr k).symm
  have hd : HasDerivAt (fun r => density r (scalar b k)) (-spectrum n 1 t k).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
  rw [hd.deriv]
  exact neg_eq_iff_eq_neg.mp (h.unique hd.ofReal_comp)
end
end HeatKernel.FirstFoot.Winding
