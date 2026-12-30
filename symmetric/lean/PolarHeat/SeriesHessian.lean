/-
A local C² convergence criterion with both differentiated sum identities.
-/
import PolarHeat.SeriesPatch

open Filter Metric
open scoped ContDiff Topology

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type} {a : E} {F : ι → E → ℝ} {f : E → ℝ}

structure JetSum (F : ι → E → ℝ) (f : E → ℝ) (a : E) : Prop where
  twice : ContDiffAt ℝ 2 f a
  first : HasSum (fun i => fderiv ℝ (F i) a) (fderiv ℝ f a)
  second : HasSum (fun i => fderiv ℝ (fderiv ℝ (F i)) a) (fderiv ℝ (fderiv ℝ f) a)

theorem jet_sum {u v : ι → ℝ} (hu : Summable u) (hv : Summable v)
    (hs : ∀ x, HasSum (fun i => F i x) (f x))
    (h : ∀ᶠ x in 𝓝 a, ∀ i, ContDiffAt ℝ 2 (F i) x ∧
      ‖fderiv ℝ (F i) x‖ ≤ u i ∧ ‖fderiv ℝ (fderiv ℝ (F i)) x‖ ≤ v i) :
    JetSum F f a := by
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff.mp h
  let U := ball a δ
  have ha : a ∈ U := mem_ball_self hδ
  have ho : IsOpen U := isOpen_ball
  have hp : IsPreconnected U := (convex_ball a δ).isPreconnected
  let D := fun i => fderiv ℝ (F i)
  let DD := fun i => fderiv ℝ (D i)
  have hb (i) (x) (hx : x ∈ U) : ‖D i x‖ ≤ u i := (hh hx i).2.1
  have hc (i) (x) (hx : x ∈ U) : ‖DD i x‖ ≤ v i := (hh hx i).2.2
  have hd (i) (x) (hx : x ∈ U) : ContDiffAt ℝ 1 (D i) x :=
    (hh hx i).1.fderiv_right (by norm_num)
  have hs₁ := local_series (G := F) ho hp hu (fun z _ => hs z)
    (fun i z hz => (hh hz i).1.differentiableAt (by norm_num)) hb
  have hs₂ := local_series (g := fderiv ℝ f) (G := D) ho hp hv
    (fun z hz => (hs₁ z hz).2) (fun i z hz => (hd i z hz).differentiableAt one_ne_zero) hc
  refine ⟨?_,(hs₁ a ha).2,(hs₂ a ha).2⟩
  have ht : ContinuousOn (fderiv ℝ (fderiv ℝ f)) U :=
    continuous_series (G := DD) hv (fun z hz => (hs₂ z hz).2)
      (fun i x hx => ((hd i x hx).continuousAt_fderiv one_ne_zero).continuousWithinAt) hc
  have hd' := local_c1 (g := fderiv ℝ f) ho (fun z hz => (hs₂ z hz).1) ht
  have hi : ContDiffOn ℝ 2 f U := by
    rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num,contDiffOn_succ_iff_fderiv_of_isOpen ho]
    exact ⟨fun z hz => (hs₁ z hz).1.differentiableWithinAt,by simp,hd'⟩
  exact hi.contDiffAt (ho.mem_nhds ha)
end
end PolarHeat.Riemann
