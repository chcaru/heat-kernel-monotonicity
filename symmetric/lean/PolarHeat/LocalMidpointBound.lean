/-
Uniform quadratic upper support for the energy gap at every midpoint in a small chart.
-/
import PolarHeat.ChartGap

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [IsManifold 𝓘(ℝ,E) ∞ X] {f u : X → ℝ} {p x : X} {z : E}
open Geometry

variable [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open Metric Bridge
variable {a b y : X}

include E in
theorem local_gap (x : X) : ∃ C : ℝ, 0 < C ∧ ∃ U ∈ 𝓝 x, ∀ a ∈ U, ∀ z ∈ U,
    ∀ b ∈ U, b ∈ midpoints a z → ∀ y ∈ U, gap a z y ≤ C * dist y b ^ 2 := by
  let e := chartAt E x
  let u := e x
  obtain ⟨P,L,h⟩ := local_shot (E := E) x
  obtain ⟨K,hK,hk⟩ := h.comparable
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp hk
  obtain ⟨C,hC,r,hr,ht⟩ := Quadratic.near (gap_smooth (E := E) x)
  let U := e.source ∩ e ⁻¹' ball u (min δ r)
  have hx := mem_chart_source E x
  refine ⟨C*K^2,by positivity,U,inter_mem (e.open_source.mem_nhds hx)
    ((e.continuousAt hx).preimage_mem_nhds (ball_mem_nhds _ (lt_min hδ hr))),
    fun a ha z hz b hb hm y hy => ?_⟩
  have ho {p} (hp : p ∈ U) : dist (e p) u < δ ∧ dist (e p) u < r :=
    lt_min_iff.mp hp.2
  have hl := (hd (y := (e b,e y)) (by
    rw [Prod.dist_eq];exact max_lt (ho hb).1 (ho hy).1)).2
  change dist (e y) (e b) ≤ K * dist (e.symm (e y)) (e.symm (e b)) at hl
  rw [e.left_inv hy.1,e.left_inv hb.1] at hl
  have hs {p} (hp : p ∈ U) : (e a,e z,e p) ∈ ball (u,u,u) r := by
    rw [mem_ball,Prod.dist_eq,Prod.dist_eq]
    exact max_lt (ho ha).2 (max_lt (ho hz).2 (ho hp).2)
  have he (p) (hp : p ∈ U) : chartGap (E := E) x (e a,e z,e p) = gap a z p := by
    change gap (e.symm (e a)) (e.symm (e z)) (e.symm (e p)) = _
    rw [e.left_inv ha.1,e.left_inv hz.1,e.left_inv hp.1]
  have hv := (he b hb).trans (gap_zero.mpr hm)
  have hmin : IsLocalMin (chartGap (E := E) x) (e a,e z,e b) :=
    Eventually.of_forall (fun _ => hv.le.trans (gap_nonneg _ _ _))
  have hh := ht _ (hs hb) _ (hs hy)
  rw [hmin.fderiv_eq_zero,_root_.zero_apply,sub_zero,hv,sub_zero,he y hy] at hh
  simp only [Prod.dist_eq,dist_self,max_eq_right dist_nonneg] at hh
  refine hh.trans ?_
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hl 2) hC.le
end
end PolarHeat.Riemann
