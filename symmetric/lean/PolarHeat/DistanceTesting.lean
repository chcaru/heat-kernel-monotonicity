/-
Continuous functions of distance determine the heat kernel at their center.
-/
import PolarHeat.HeatUniqueness

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable {U W : ℝ → X → ℝ} {t r : ℝ} {f g : X → ℝ}

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (k : HeatKernel E μ K) {x y z : X}

include k
variable [CompactSpace X]

lemma HeatKernel.distance_le (ht : 0 < t)
    (h : ∀ a : ℝ → ℝ, Continuous a →
      action μ K (fun w => a (dist x w)) t y = action μ K (fun w => a (dist x w)) t z) :
    K t y x ≤ K t z x := by
  haveI := k.volume.1
  by_contra! he
  have ho : ∀ᶠ w in 𝓝 x, K t z w < K t y w :=
    (isOpen_lt (k.row ht z) (k.row ht y)).mem_nhds he
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp ho
  let a := fun u : ℝ => max (r-u) 0
  let f := fun w => a (dist x w)
  have ha : Continuous a := by unfold a;fun_prop
  have hf : Continuous f := ha.comp (continuous_const.dist continuous_id)
  have hm (w : X) : 0 ≤ (K t y w-K t z w)*f w := by
    by_cases hw : dist x w < r
    · exact mul_nonneg (sub_nonneg.mpr (hb (by rwa [Metric.mem_ball,dist_comm])).le)
        (le_max_right _ _)
    simp [f,a,max_eq_right (sub_nonpos.mpr (le_of_not_gt hw))]
  have h0 : ∫ w, (K t y w-K t z w)*f w ∂μ = 0 := by
    have hh := sub_eq_zero.mpr (h a ha)
    rw [action,action,if_neg ht.ne',if_neg ht.ne',
      ← integral_sub (f := fun w => K t y w * a (dist x w))
        (g := fun w => K t z w * a (dist x w)) (Walk.int ((k.row ht y).mul hf) μ)
        (Walk.int ((k.row ht z).mul hf) μ)] at hh
    simpa only [← sub_mul] using! hh
  have hc := ((k.row ht y).sub (k.row ht z)).mul hf
  have hz := k.vanishes hc ((integral_eq_zero_iff_of_nonneg hm (Walk.int hc μ)).mp h0)
  have hp : 0 < f x := by simpa [f,a] using hr
  exact (mul_pos (sub_pos.mpr he) hp).ne' (congrFun hz x)

theorem HeatKernel.distance_test (ht : 0 < t)
    (h : ∀ a : ℝ → ℝ, Continuous a →
      action μ K (fun w => a (dist x w)) t y = action μ K (fun w => a (dist x w)) t z) :
    K t y x = K t z x :=
  le_antisymm (k.distance_le ht h) (k.distance_le ht (fun a ha => (h a ha).symm))

end
end PolarHeat.Riemann
