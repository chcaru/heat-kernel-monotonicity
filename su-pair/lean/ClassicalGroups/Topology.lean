/-
The length and operator topologies coincide. The ambient chord
is exactly the norm of the difference for the half-trace form.
-/
import ClassicalGroups.Fundamental

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Family

theorem topology_of_compact {D : Type*} [t : TopologicalSpace D] [CompactSpace D]
    (d : MetricSpace D) (h : ∀ x, Tendsto (fun y => d.dist y x) (𝓝 x) (𝓝 0)) :
    t = d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
  let t' := d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  have hc : @Continuous D D t t' id := by
    apply (@continuous_iff_continuousAt D D t t' id).mpr
    intro x
    exact @tendsto_iff_dist_tendsto_zero _ _ d.toPseudoMetricSpace id (@nhds D t x) x |>.mpr (h x)
  haveI : @T2Space D t' := by
    letI := d
    infer_instance
  let e := @Continuous.homeoOfEquivCompactToT2 D D t t' _ _ (Equiv.refl D) hc
  exact le_antisymm (continuous_id_iff_le.mp hc)
    (@continuous_id_iff_le D t' t |>.mp (@Homeomorph.continuous_invFun D D t t' e))

namespace Model

variable [FiniteDimensional ℂ E] (M : Model E)

theorem trace_chord (P Q : M.El) :
    traceForm (rep P - rep Q) (rep P - rep Q) = M.chord P Q ^ 2 := by
  rw [traceForm,tr_energy _ (M.frame P Q).b]
  simp only [_root_.sub_apply,rep_apply,M.chord_eq]
  ring

theorem dist_cont (P : M.El) :
    Tendsto (fun Q => M.dist Q P) (𝓝 P) (𝓝 0) := by
  have hc := (M.continuous_penalty P).continuousAt (x := P)
  have hz : M.chord P P = 0 :=
    le_antisymm ((M.chord_le _ _).trans_eq ((M.dist_zero _ _).mpr rfl)) (M.chord_nn ..)
  have hh : Tendsto (fun Q => M.chord P Q) (𝓝 P) (𝓝 0) := by
    simpa only [sqrt_sq (M.chord_nn ..),hz,show (0:ℝ)^2 = 0 by norm_num,sqrt_zero] using hc.tendsto.sqrt
  have ht := hh.const_mul (π/2)
  rw [mul_zero] at ht
  exact squeeze_zero (fun _ => M.dist_nn _ _)
    (fun Q => (M.dist_symm Q P).trans_le (M.chord_lower _ _)) ht

theorem metric_topology :
    groupTopology (T := M.T) = M.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace :=
  topology_of_compact M.metric (M.dist_cont)
end Model

end Polar
end
end HeatKernel.ClassicalGroups
