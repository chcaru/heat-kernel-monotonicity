/-
Pass from the independent point-source equation, at every pole, to the
diagonal profile. No input from the numerical checks is required.
-/
import SU4.Path
import SU4.Ray

open Finset Filter MeasureTheory Real
open scoped Topology Matrix.Norms.L2Operator

namespace Review.Four
noncomputable section

open HeatKernel.FirstFoot
open HeatKernel.FirstFoot.Witness
open Turns MatrixHeat Geodesic Geometric

lemma trace_formula : traceTerm = Witness.first := by
  ext s
  unfold traceTerm Witness.first Witness.value freqR
  norm_num
  rw [show π / 8 * s = π*s/8 by ring,
    show 11*π/8 * s = 11*π*s/8 by ring,
    show 5*π/8 * s = 5*π*s/8 by ring]
  ring

theorem motion : moving critical := by
  refine ⟨critical_start, critical_decreases, fun t ht =>
    ⟨critical_inside ht, critical_speed ht⟩, root 0,
    (location (good (by norm_num [Witness.unit]))).1,critical_limit,?_⟩
  rw [trace_formula]
  exact fun _ hs => first_unique hs

theorem bounds {t : ℝ} (ht : 3/2 ≤ t) : profileBounds (Witness.profile t) (critical t) t :=
  ⟨convexity ht,fun _ hs => profile_curvature ht hs,
    fun _ hs => only_critical ht hs,fun _ hs => minimum ht hs,
    fun _ hs => positive ht hs,fun _ _ => increment ht,gap_bound ht⟩

theorem answer : question := by
  refine ⟨Geodesic.answer, path, critical, path_geometry, motion, ?_⟩
  intro μ hμ hprob B hb h a K hk t ht
  have hn : 0 < 4 := by decide
  have hp : 0 < t := by linarith
  have hc : Frame B := ⟨hb.1,hb.2.2⟩
  rw [identify hn μ] at hk
  have he := ((solves hn hc h a K).mp hk).unique hp
  have hf : (fun s => K t (a * path s)) = Witness.profile t := by
    funext s
    have hz : Coordinates (path s).val (turns s) :=
      ⟨turns_sum s,1,by simp [path_point]⟩
    rw [he,heat,inv_mul_cancel_left,Witness.profile,Weyl.density_spec hn hp _ hz,Complex.ofReal_re]
  rw [hf]
  exact bounds ht

#print axioms Review.Four.answer

end
end Review.Four
