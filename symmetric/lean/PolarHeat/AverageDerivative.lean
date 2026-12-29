/-
Continuous linearity of integration and the Gaussian time derivative in the uniform norm.
-/
import PolarHeat.CorrectedJet
import Mathlib.Analysis.SpecialFunctions.Exponential

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Face
noncomputable section


open MeasureTheory

variable {X : Type} [TopologicalSpace X]



variable [CompactSpace X]

lemma Average.norm (E : Average X) (f : C(X,ℝ)) : ‖E.val f‖ ≤ ‖f‖ := by
  rw [Real.norm_eq_abs]
  have h : |E.val f| ≤ E.val (‖f‖ • (1 : C(X,ℝ))) := by
    apply E.bound
    intro x
    simpa using f.norm_coe_le_norm x
  simpa [E.one] using h

def Average.linear (E : Average X) : C(X,ℝ) →L[ℝ] ℝ :=
  E.val.mkContinuous 1 (fun f => by rw [one_mul]; exact E.norm f)

lemma Average.deriv (E : Average X) {f : ℝ → C(X,ℝ)} {d : C(X,ℝ)} {u : ℝ}
    (h : HasDerivAt f d u) : HasDerivAt (fun v => E.val (f v)) (E.val d) u :=
  E.linear.hasFDerivAt.comp_hasDerivAt u h

lemma exp_value (f : C(X,ℝ)) (x : X) : (NormedSpace.exp f) x = Real.exp (f x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.map_exp (ContinuousMap.evalAlgHom ℝ ℝ x) ((ContinuousMap.evalCLM ℝ x).continuous) f

def profile (f : C(X,ℝ)) (u : ℝ) : C(X,ℝ) :=
  NormedSpace.exp ((-1/(4*u)) • f)

lemma profile_eq (f : C(X,ℝ)) (u : ℝ) (x : X) :
    profile f u x = Real.exp (-f x/(4*u)) := by
  rw [profile,exp_value,ContinuousMap.smul_apply,smul_eq_mul]
  congr 1
  ring

lemma profile_deriv (f : C(X,ℝ)) {u : ℝ} (hu : 0 < u) : HasDerivAt (profile f)
    ((1/(4*u^2)) • (profile f u * f)) u := by
  have h : HasDerivAt (fun r => -1/(4*r)) (1/(4*u^2)) u := by
    convert! (hasDerivAt_const u (-1:ℝ)).div ((hasDerivAt_id' u).const_mul 4) (by positivity) using 1
    field_simp
    ring
  exact (hasDerivAt_exp_smul_const f (-1/(4*u))).scomp u h
end
end PolarHeat.Face
