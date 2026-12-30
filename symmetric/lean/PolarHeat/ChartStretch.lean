/-
Comparison between distance from a point and distance in a chart.
-/
import PolarHeat.DistanceLinearization

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open Metric Module

lemma stretch_chart (x : X) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ w in 𝓝 (chartAt E x x),
      dist ((chartAt E x).symm w) x ≤ K * dist w (chartAt E x x) := by
  let C := chartAt E x
  let a := C x
  have hp := mem_chart_source E x
  have hi : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ C.symm a :=
    contMDiffOn_chart_symm.contMDiffAt (C.open_target.mem_nhds (C.map_source hp))
  let D : E →L[ℝ] TangentSpace 𝓘(ℝ,E) (C.symm a) := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) C.symm a
  refine ⟨‖D‖+1,by positivity,?_⟩
  have ht : Tendsto (fun w => w-a) (𝓝 a) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 a)).sub_const a
  filter_upwards [ht.eventually (distance_error hi one_pos)] with w hw
  change |dist (C.symm (a + (w-a))) (C.symm a)^2 - ‖D (w-a)‖^2| ≤ 1 * ‖w-a‖^2 at hw
  change dist (C.symm w) x ≤ (‖D‖+1) * dist w a
  have ha : C.symm a = x := C.left_inv hp
  rw [add_sub_cancel,show dist (C.symm w) (C.symm a) = dist (C.symm w) x by rw [ha]] at hw
  rw [dist_eq_norm,add_mul,one_mul]
  have hf := pow_le_pow_left₀ (norm_nonneg _) (D.le_opNorm (w-a)) 2
  apply le_of_sq_le_sq _ (by positivity)
  rw [one_mul] at hw
  refine (sub_le_iff_le_add'.mp (le_trans (le_abs_self _) hw)).trans
    ((add_le_add_left hf _).trans ?_)
  rw [add_sq]
  exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _
end
end PolarHeat.Riemann
