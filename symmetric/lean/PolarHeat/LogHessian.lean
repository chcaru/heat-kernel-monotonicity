/-
Calculate both spatial derivatives of the true leading amplitude at all interior B3 points.
-/
import PolarHeat.LogVector

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Face

variable {f : Fin 3 → V} {r : ℝ} {x y z : V} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}


open Triple
open scoped ContDiff

lemma log_regular {a : V} (h : active ⟪a,x⟫) :
    ContDiffAt ℝ 2 (fun x => logFactor ⟪a,x⟫) x := by
  have hp := mul_ne_zero pi_ne_zero h.ne
  have hf : ContDiff ℝ 2 (fun x => π*⟪a,x⟫) := contDiff_const.mul (contDiff_const.inner ℝ contDiff_id)
  have hd := ((hf.sin.contDiffAt.div hf.contDiffAt hp).log (div_ne_zero h.sin hp)).neg
  apply hd.congr_of_eventuallyEq
  filter_upwards [hf.continuous.continuousAt.eventually_ne hp] with y hy
  simp only [logFactor,Pi.div_apply,sinc_of_ne_zero hy]

lemma Generic.smooth (h : Generic R x) : ContDiffAt ℝ 2 (amp R) x := by
  refine ContDiffAt.exp (ContDiffAt.sum fun i _ => ?_)
  exact contDiffAt_const.mul (log_regular (h i))

lemma Generic.amp_direction (h : Generic R x) (v : V) :
    fderiv ℝ (amp R) x v = amp R x * ⟪vector R rt x-vector R ct x,v⟫ := by
  rw [← amp_vector]
  exact (fixed_line (h.smooth.differentiableAt (by norm_num)) v).unique
    (amp_deriv R v fun i => Or.inr (h i).sin)

lemma Generic.amp_second (h : Generic R x) (v : V) :
    second (amp R) x v v = amp R x *
      (⟪vector R rt x-vector R ct x,v⟫^2 + (diagonal R rt 0 x v - diagonal R ct (π^2) x v)) := by
  have hd : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have ht := (h.smooth.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hs := (ht.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (by simp)).clm_apply
    (hasDerivAt_const (0:ℝ) v)
  simp only [Function.comp_def,map_zero,add_zero] at hs
  apply hs.unique
  have hp := (amp_deriv R v fun i => Or.inr (h i).sin).mul
    ((h.vector_deriv rational_law v).sub (h.vector_deriv trigonometric_law v))
  refine (hp.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [amp_vector,inner_sub_left,zero_smul,add_zero,Pi.sub_apply]
    ring
  filter_upwards [hd.continuousAt.eventually (show ∀ᶠ z in 𝓝 (x+(0:ℝ) • v), Generic R z by
    simpa using h.near)] with t ht'
  simp only [Pi.mul_apply,Pi.sub_apply,ht'.amp_direction,inner_sub_left]
end
end PolarHeat.ClassicalType
