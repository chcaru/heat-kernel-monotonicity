/-
A single sufficiently early time rules out every fixed positive lower
bound on the ratio. Only a weak comparison of two values is needed.
-/
import FootCurvature.Collapse
import FootCurvature.Scale
import FootCurvature.Chord

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.FootCurvature
noncomputable section

open Turns Weyl MatrixHeat

open CommonRay Geometric Wronskians MetricHeat

variable {d : ℕ} {t a e : ℝ}
variable {u v : ℕ → ℝ}

theorem uniform_loss (hd : 2 ≤ d) (ht : 0 < t) (hb : 0 < bend d t (projection d) 1)
    (hg : gain d t (e/2) < 0) (hu : ∀ k, 0 < u k) (hv : ∀ k, 0 < v k)
    (hl : Tendsto u atTop (𝓝 0)) (hl' : Tendsto v atTop (𝓝 0)) :
    ∀ᶠ k in atTop, e ≤ v k/u k → jump d t (u k) (v k) < 0 := by
  obtain ⟨hp,hp'⟩ := projection_bounds hd
  have hy := hl.const_sub (projection d)
  have hz := hl'.const_sub 1
  rw [sub_zero] at hy hz
  have hh : ∀ᶠ k in atTop, ∃ s ∈ Set.Ioo (1-v k) 1, jump d t (u k) (v k) =
      v k * (-u k*edgeSlope d t (projection d-u k) - v k/2*bend d t (projection d-u k) s) := by
    filter_upwards [hy.eventually (lt_mem_nhds hp)] with k hk
    exact chord d ht (hv k) hk (by linarith [hu k])
  obtain ⟨s,hs,hs'⟩ := eventually_iff_exists_mem.mp hh
  choose! j hj using hs'
  have hj' : ∀ᶠ k in atTop, j k ∈ Set.Ioo (1-v k) 1 ∧ jump d t (u k) (v k) =
      v k * (-u k*edgeSlope d t (projection d-u k) - v k/2*bend d t (projection d-u k) (j k)) :=
    mem_of_superset hs fun x hx => hj x hx
  have hjt : Tendsto j atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hz tendsto_const_nhds
      (hj'.mono fun _ h => h.1.1.le) (hj'.mono fun _ h => h.1.2.le)
  have hb' := ((continuous_bend d ht).tendsto (projection d,1)).comp (hy.prodMk_nhds hjt)
  have ha := ((continuous_edge d ht).tendsto _).comp hy
  have hc := ha.neg.sub (hb'.const_mul (e/2))
  filter_upwards [hj',hb'.eventually (lt_mem_nhds hb),hc.eventually (gt_mem_nhds hg)]
    with k hk hb₁ hg₁
  intro he
  rw [hk.2]
  apply mul_neg_of_pos_of_neg (hv k)
  have hh := mul_le_mul_of_nonneg_right ((le_div_iff₀ (hu k)).mp he) (le_of_lt hb₁)
  have hloss := mul_neg_of_pos_of_neg (hu k) hg₁
  simp only [Function.comp_apply] at hh hloss
  linarith

theorem necessary (hd : 2 ≤ d) (hu : ∀ k, 0 < u k) (hv : ∀ k, v k ∈ Set.Ioc (0:ℝ) 1)
    (hl : Tendsto u atTop (𝓝 0)) (hs : Test d u v) :
    Tendsto (fun k => v k/u k) atTop (𝓝 0) := by
  have hl' := collapse hd hl hv hs
  refine tendsto_order.2 ⟨fun _ he => Eventually.of_forall fun k =>
    he.trans (div_pos (hv k).1 (hu k)),?_⟩
  intro e he
  obtain ⟨t,hs',ht,hb,hg⟩ := (hs.and_eventually (early hd (half_pos he))).exists
  filter_upwards [hs',uniform_loss hd ht hb hg hu (fun k => (hv k).1) hl hl'] with k hk hh
  exact lt_of_not_ge fun hc => (sub_nonneg.mpr hk).not_gt (hh hc)

end
end HeatKernel.FirstFoot.FootCurvature
