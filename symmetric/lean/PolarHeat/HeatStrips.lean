/-
Affine-in-time multiples of a heat solution and restrictions to compact strips.
-/
import PolarHeat.SmoothLaplacian
import PolarHeat.HeatForcing

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

variable {u v f g : ℝ → X → ℝ} {t : ℝ}

theorem Solution.smul (h : Solution E u) (a : ℝ) :
    Solution E (fun s y => a * u s y) where
  continuous := continuousOn_const.mul h.continuous
  twice s hs x := contDiffAt_const.mul (h.twice s hs x)
  equation s hs x := by
    rw [laplacian_smul (h.twice s hs)]
    exact (h.equation s hs x).const_mul a

theorem Solution.linear (h : Solution E u) (t : ℝ) :
    Forced E (fun s y => s * u s y) u t where
  continuous := continuous_fst.continuousOn.mul
    (h.continuous.mono (fun z hz => ⟨hz.1.1,hz.2⟩))
  twice s hs x := contDiffAt_const.mul (h.twice s hs.1 x)
  equation s hs x := by
    rw [laplacian_smul (h.twice s hs.1)]
    simpa [add_comm] using! ((hasDerivAt_id' s).mul (h.equation s hs.1 x))

theorem Forced.slice (h : Forced E u f t) {s : ℝ} (hs : s ∈ Set.Icc 0 t) :
    Continuous (u s) := h.continuous.comp_continuous
      (continuous_const.prodMk continuous_id) (fun x => ⟨hs,Set.mem_univ x⟩)

theorem Forced.interval (h : Forced E u f t) {s b : ℝ} (hs : 0 ≤ s) (hb : s+b ≤ t) :
    Forced E (fun r => u (s+r)) (fun r => f (s+r)) b where
  continuous := h.continuous.comp
    (show ContinuousOn (fun z : ℝ × X => (s+z.1,z.2)) _ from
      (by fun_prop : Continuous (fun z : ℝ × X => (s+z.1,z.2))).continuousOn)
    (fun _ hz => ⟨⟨add_nonneg hs hz.1.1,(add_le_add_right hz.1.2 s).trans hb⟩,hz.2⟩)
  twice _ hr := h.twice _ ⟨add_pos_of_nonneg_of_pos hs hr.1,(add_le_add_right hr.2 s).trans hb⟩
  equation r hr x := by
    have hh := (h.equation _ ⟨add_pos_of_nonneg_of_pos hs hr.1,
      (add_le_add_right hr.2 s).trans hb⟩ x).comp_of_eq r ((hasDerivAt_id' r).const_add s) rfl
    rw [mul_one] at hh
    exact hh
end
end PolarHeat.Riemann
