/-
Joint smoothness at every positive time and the first two directional derivatives.
-/
import PolarHeat.PolarDerivative
import PolarHeat.SecondRules

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {ι : Type} {t u : ℝ} {x v w : V} {z : ℝ × V}

namespace Spectrum

variable [FiniteDimensional ℝ V] (D : Spectrum V ι)

theorem smooth : ContDiffOn ℝ ∞ D.traceAt {z | 0 < z.1} := by
  have ho : IsOpen {z : ℝ × V | 0 < z.1} := isOpen_lt continuous_const continuous_fst
  have hd (U : Spectrum V ι) : DifferentiableOn ℝ U.traceAt {z | 0 < z.1} :=
    fun _ hz => (U.derivative hz).differentiableAt.differentiableWithinAt
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing D with
  | zero => simpa using (hd D).continuousOn
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen ho,contDiffOn_clm_apply]
    exact ⟨hd D,fun h => by simp at h,fun b =>
      (ih (D.step b)).congr fun _ hz => D.step_eq hz b⟩

def profile (t : ℝ) (x : V) := (D.traceAt (t,x)).re

theorem joint : ContDiffOn ℝ ∞ (Function.uncurry D.profile) {z | 0 < z.1} :=
  Complex.reCLM.contDiff.comp_contDiffOn D.smooth

theorem spatial (ht : 0 < t) : ContDiff ℝ ∞ (D.profile t) :=
  D.joint.comp_contDiff (f := fun x => (t,x)) (contDiff_const.prodMk contDiff_id) fun _ => ht

lemma joint_step (hz : 0 < z.1) (b : ℝ × V) :
    fderiv ℝ (Function.uncurry D.profile) z b = (D.step b).profile z.1 z.2 := by
  have he := Complex.reCLM.hasFDerivAt.comp z (D.derivative hz).differentiableAt.hasFDerivAt
  change fderiv ℝ (Complex.reCLM ∘ D.traceAt) z b = Complex.reCLM ((D.step b).traceAt z)
  rw [he.fderiv,ContinuousLinearMap.comp_apply,D.step_eq hz]

lemma slope (ht : 0 < t) (x v : V) :
    fderiv ℝ (D.profile t) x v = (D.step (0,v)).profile t x := by
  have h := (D.joint.differentiableOn (by simp) (t,x) ht).differentiableAt
    ((isOpen_lt continuous_const continuous_fst).mem_nhds ht)
  have hp := (hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x)
  have he := h.hasFDerivAt.comp x hp
  change fderiv ℝ ((Function.uncurry D.profile) ∘ (fun y => (t,y))) x v = _
  rw [he.fderiv,ContinuousLinearMap.comp_apply]
  exact D.joint_step (z := (t,x)) ht (0,v)

lemma twice (ht : 0 < t) : ContDiff ℝ 2 (D.profile t) := by
  simpa using contDiff_infty.mp (D.spatial ht) 2

lemma mixed (ht : 0 < t) (x v w : V) :
    second (D.profile t) x v w = ((D.step (0,w)).step (0,v)).profile t x := by
  have h := fixed_second (D.twice ht) x v w
  simp_rw [D.slope ht] at h
  exact (h.unique (fixed_line (((D.step (0,w)).spatial ht).differentiable
    (by simp) _) _)).trans ((D.step (0,w)).slope ht _ _)

end Spectrum
end
end PolarHeat
