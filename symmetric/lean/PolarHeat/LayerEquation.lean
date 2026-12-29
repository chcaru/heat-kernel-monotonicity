/-
The heat equation holds separately on each finite level. The argument uses the open regular set only.
-/
import PolarHeat.LayerDerivative
import Mathlib.Analysis.Calculus.Deriv.Prod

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


lemma time_derivative (ht : 0 < t) (x : V) :
    HasDerivAt (fun s => D.profile s x) ((D.step (1,0)).profile t x) t := by
  have h := (D.joint.differentiableOn (by simp) (t,x) ht).differentiableAt
    ((isOpen_lt continuous_const continuous_fst).mem_nhds ht)
  rw [← D.joint_step (z := (t,x)) ht]
  exact h.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))

lemma layer_time (r : ℝ) (x : V) :
    (D.step (1,0)).layer r x = -r * D.layer r x := by
  rw [layer,D.indices_step,layer,mul_sum]
  apply sum_congr rfl
  intro i hi
  change (D.coeff i * D.phase i (1,0) * Complex.exp _).re = _
  rw [phase_apply,mode]
  simp [step,(D.indices_iff i).mp hi]
  ring

lemma extract_slope (x v : V) : D.Extracts (fun t => fderiv ℝ (D.profile t) x v)
    (fun r => fderiv ℝ (D.layer r) x v) := by
  simp_rw [layer_derivative]
  have h := (D.step (0,v)).extract x
  exact ⟨h.1, fun t ht => by simp only [D.slope ht];exact h.2 t ht⟩

lemma extract_mixed (x v : V) : D.Extracts (fun t => second (D.profile t) x v v)
    (fun r => second (D.layer r) x v v) := by
  simp_rw [layer_mixed]
  have h := ((D.step (0,v)).step (0,v)).extract x
  exact ⟨h.1, fun t ht => by simp only [D.mixed ht];exact h.2 t ht⟩

lemma extract_op (R : κ → Factor V) (x : V) :
    D.Extracts (fun t => radialOp R (D.profile t) x) (fun r => radialOp R (D.layer r) x) :=
  (Extracts.sum (fun i => D.extract_mixed x (stdOrthonormalBasis ℝ V i))).add
    (Extracts.sum (fun i => (D.extract_slope x (R i).a).mul ((R i).m * π * cot ((R i).phase x))))

theorem layer_equation (R : κ → Factor V) (x : V)
    (h : ∀ t, 0 < t → HasDerivAt (fun s => D.profile s x)
      (radialOp R (D.profile t) x) t) (r : ℝ) :
    radialOp R (D.layer r) x = -r * D.layer r x := by
  rw [← layer_time]
  have a : D.Extracts (fun s => (D.step (1,0)).profile s x)
      (fun r => (D.step (1,0)).layer r x) := (D.step (1,0)).extract x
  exact (D.extract_op R x).unique a (fun t ht => (h t ht).unique (D.time_derivative ht x)) r

end Spectrum
end
end PolarHeat
