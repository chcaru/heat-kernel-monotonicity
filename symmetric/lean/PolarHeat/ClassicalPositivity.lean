/-
Strict positivity from symmetry, time analyticity and connectedness.
-/
import PolarHeat.HeatIdentify
import PolarHeat.HeatSeries

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

variable [CompactSpace X] {K : ℝ → X → X → ℝ} {t u : ℝ} {x y : X}

namespace HeatKernel
variable (k : HeatKernel E μ K)
include k

lemma zero_pair (ht : 0 < t) (hu : 0 < u) (h : K (t+u) x y = 0) (z : X) :
    K t x z * K u z y = 0 := by
  haveI := k.volume.1
  have hc : Continuous (fun w => K t x w * K u w y) := (k.row ht x).mul (k.column hu y)
  rw [k.law ht hu] at h
  have ha := (integral_eq_zero_iff_of_nonneg
    (fun w => mul_nonneg (k.nonneg ht x w) (k.nonneg hu w y)) (Walk.int hc μ)).mp h
  exact congrFun (k.vanishes hc ha) z

lemma diag_pos (hs : ∀ s, 0 < s → ∀ a b, K s a b = K s b a)
    (ht : 0 < t) (x : X) : 0 < K t x x := by
  refine (k.nonneg ht x x).lt_of_ne (fun he => ?_)
  have hz : K (t/2 + t/2) x x = 0 := by rw [add_halves,he]
  have hh (y : X) : K (t/2) x y = 0 := by
    have h := k.zero_pair (half_pos ht) (half_pos ht) hz y
    rw [hs _ (half_pos ht) y x] at h
    exact mul_self_eq_zero.mp h
  simpa only [hh,integral_zero,zero_ne_one] using k.unit (half_pos ht) x

theorem strict_positive [PreconnectedSpace X]
    (hs : ∀ s, 0 < s → ∀ a b, K s a b = K s b a)
    (ha : ∀ a b, AnalyticOnNhd ℝ (fun s => K s a b) (Set.Ioi (0:ℝ)))
    (ht : 0 < t) (x y : X) : 0 < K t x y := by
  let U := {z | 0 < K t x z}
  have ho : IsOpen U := isOpen_lt continuous_const (k.row ht x)
  have hc : IsOpen Uᶜ := by
    refine isOpen_iff_mem_nhds.mpr (fun z hz => ?_)
    have h : K t x z = 0 := le_antisymm (not_lt.mp hz) (k.nonneg ht _ _)
    have he : (fun s => K s x z) =ᶠ[𝓝 (t/2)] (fun _ => 0) := by
      filter_upwards [Ioo_mem_nhds (half_pos ht) (half_lt_self ht)] with s hs'
      have hq : K ((t-s)+s) x z = 0 := by rw [sub_add_cancel,h]
      have hu := sub_pos.mpr hs'.2
      exact (mul_eq_zero.mp (k.zero_pair hu hs'.1 hq x)).resolve_left (k.diag_pos hs hu x).ne'
    have hh : K (t+t) x z = 0 := (ha x z).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const isPreconnected_Ioi (half_pos ht) he (add_pos ht ht)
    filter_upwards [(k.column ht z).continuousAt.eventually (lt_mem_nhds (k.diag_pos hs ht z))]
      with w hw
    have h₁ := (mul_eq_zero.mp (k.zero_pair ht ht hh w)).resolve_right hw.ne'
    exact not_lt.mpr h₁.le
  have hup : U = Set.univ := IsClopen.eq_univ ⟨isOpen_compl_iff.mp hc,ho⟩
    ⟨x,k.diag_pos hs ht x⟩
  exact show y ∈ U by rw [hup]; trivial

end HeatKernel
end
end PolarHeat.Riemann
