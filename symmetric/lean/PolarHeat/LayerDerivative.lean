/-
Finite frequency sums and their directional derivatives at a tied eigenvalue.
-/
import PolarHeat.Layer

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE ContDiff

variable {ι : Type} {D : Spectrum V ι} {r t : ℝ} {x u v : V}
    {L : Submodule ℤ V} {κ : Type} [Fintype κ] {R : κ → Factor V}

namespace Spectrum

variable [FiniteDimensional ℝ V] (D : Spectrum V ι)


lemma mode_zero (i : ι) (x : V) : D.mode x i = (D.term i (0,x)).re := by
  simp [term_re]

lemma mode_smooth (i : ι) : ContDiff ℝ ∞ (fun x => D.mode x i) := by
  simp_rw [D.mode_zero,term]
  exact Complex.reCLM.contDiff.comp (f := fun x => D.coeff i * Complex.exp (D.phase i (0,x))) (by fun_prop)

lemma mode_derivative (i : ι) (x v : V) :
    fderiv ℝ (fun y => D.mode y i) x v = (D.step (0,v)).mode x i := by
  have hp := (hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x)
  have he := Complex.reCLM.hasFDerivAt.comp x ((D.diff_term i _).comp x hp)
  simp_rw [mode_zero]
  change fderiv ℝ (Complex.reCLM ∘ D.term i ∘ (fun y => ((0:ℝ),id y))) x v = _
  rw [he.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    _root_.smul_apply]
  change (D.term i (0,x) * D.phase i (0,v)).re = _
  simp only [term,step]
  change _ = (D.coeff i * D.phase i (0,v) * Complex.exp (D.phase i (0,x))).re
  congr 1;ring

lemma layer_smooth (r : ℝ) : ContDiff ℝ ∞ (D.layer r) :=
  ContDiff.sum fun i _ => D.mode_smooth i

lemma layer_derivative (r : ℝ) (x v : V) :
    fderiv ℝ (D.layer r) x v = (D.step (0,v)).layer r x := by
  have h := HasFDerivAt.fun_sum (A := fun i x => D.mode x i) (u := D.indices r)
    (fun i _ => ((D.mode_smooth i).differentiable (by simp) x).hasFDerivAt)
  unfold layer
  rw [h.fderiv,_root_.sum_apply,D.indices_step]
  exact sum_congr rfl fun i _ => D.mode_derivative i x v

lemma layer_mixed (r : ℝ) (x v w : V) :
    second (D.layer r) x v w = ((D.step (0,w)).step (0,v)).layer r x := by
  have h := fixed_second (contDiff_infty.mp (D.layer_smooth r) 2) x v w
  simp_rw [D.layer_derivative] at h
  exact (h.unique (fixed_line (((D.step (0,w)).layer_smooth r).differentiable
    (by simp) _) _)).trans ((D.step (0,w)).layer_derivative _ _ _)

end Spectrum
end
end PolarHeat
