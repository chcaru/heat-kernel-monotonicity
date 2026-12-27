/-
Theorem 8.1 and the two local widths on the first edge, n = d+2.
Use the same chart, distance and density as in MetricStatement.
The variable r is a fraction of the distance to the endpoint.
"Eventually" in k may depend on the fixed time, cutoff or mixture.
-/
import FootCurvature

open HeatKernel.FirstFoot HeatKernel.FirstFoot.Turns HeatKernel.FirstFoot.MatrixHeat
open HeatKernel.FirstFoot.MetricHeat HeatKernel.FirstFoot.Weyl
open HeatKernel.FirstFoot.CommonRay HeatKernel.FirstFoot.SmallRanks
open HeatKernel.FirstFoot.FootCurvature
open MeasureTheory Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff

namespace WidthStatement
noncomputable section

variable {d e : ℕ} {B : Fin e → Mat (d+2)}
variable {u v : ℕ → ℝ} {t y w τ : ℝ} {ν : Measure ℝ} {ρ : ℝ → ℝ}

theorem main (hd : 2 ≤ d) (hu : ∀ k, 0 < u k) (hv : ∀ k, v k ∈ Set.Ioc (0:ℝ) 1)
    (hl : Tendsto u atTop (𝓝 0)) :
    (Test d u v ↔ Tendsto (fun k => v k/u k) atTop (𝓝 0)) ∧
    (Test d u v ↔ HalfLines d u v) ∧ (Test d u v ↔ AllMixtures d u v) :=
  sharp hd hu hv hl

theorem weak (hd : 2 ≤ d) (hu : ∀ k, 0 < u k) (hv : ∀ k, v k ∈ Set.Ioc (0:ℝ) 1)
    (hl : Tendsto u atTop (𝓝 0)) :
    (∃ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ k in atTop,
      density t (onAxis d (projection d-u k) (1-v k)) ≤
      density t (onAxis d (projection d-u k) 1)) ↔
    Tendsto (fun k => v k/u k) atTop (𝓝 0) :=
  (main hd hu hv hl).1

theorem times (hd : 2 ≤ d) (hu : ∀ k, 0 < u k) (hv : ∀ k, v k ∈ Set.Ioc (0:ℝ) 1)
    (hl : Tendsto u atTop (𝓝 0)) (hs : Test d u v) (ht : 0 < τ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop,
      let y := projection d-u k
      let J := Set.Icc (1-v k) 1
      y ∈ Set.Ioo (0:ℝ) 1 ∧ 1-v k ∈ Set.Ioo (0:ℝ) 1 ∧ ∀ a : SU (d+2), ∀ t, τ ≤ t →
        let f := fun r => heat t a (a * onAxis d y r)
        (∀ r ∈ J, c*u k*fast (d+2) t ≤ deriv f r) ∧ StrictMonoOn f J := by
  obtain ⟨c,hc,h⟩ := (main hd hu hv hl).2.1.mp hs τ ht
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with k hk
  refine ⟨hk.1,hk.2.1,fun a t ht => ?_⟩
  simpa only [heat,inv_mul_cancel_left] using hk.2.2 ⟨t,ht⟩

theorem mixtures (hd : 2 ≤ d) (hu : ∀ k, 0 < u k) (hv : ∀ k, v k ∈ Set.Ioc (0:ℝ) 1)
    (hl : Tendsto u atTop (𝓝 0)) (hs : Test d u v) (hc : Centering (d+2) ν ρ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop,
      let y := projection d-u k
      let J := Set.Icc (1-v k) 1
      y ∈ Set.Ioo (0:ℝ) 1 ∧ 1-v k ∈ Set.Ioo (0:ℝ) 1 ∧ ∀ a : SU (d+2),
        let f := fun r => ∫ t, heat t a (a * onAxis d y r) - ρ t ∂ν
        (∀ r ∈ J, c*u k ≤ deriv f r) ∧ StrictMonoOn f J := by
  obtain ⟨c,hc',h⟩ := (main hd hu hv hl).2.2.mp hs ν ρ hc
  refine ⟨c,hc',?_⟩
  filter_upwards [h] with k hk
  refine ⟨hk.1,hk.2.1,fun a => ?_⟩
  simpa only [renormalized,heat,inv_mul_cancel_left,mul_one] using hk.2.2 ()

theorem geometry (h : Axes B) (hy : y ∈ Set.Ioo (0:ℝ) 1) :
    0 < reach d y ∧ ∀ a : SU (d+2),
      let γ := fun r => a * onAxis d y (r/reach d y)
      γ 0 = a ∧ h.Segment γ (reach d y) ∧
      (∀ r s, 0 ≤ r → r ≤ s → s ≤ reach d y → h.space.dist (γ r) (γ s) = s-r) :=
  axis_segment h hy

theorem coefficients (hd : 0 < d) (hy : 0 < y) (hy' : y < 1) {i : ℕ} (hi : i ≤ 2)
    (k : ℕ) :
    Tendsto (fun T : ℝ => (T⁻¹)^(i+k) *
      (entry d (d+i) k y T / entry d d 0 y T)) atTop (𝓝 ((-2)^i * (-2*y)^k)) :=
  ratio_limit k hd hy hy' hi

theorem radial (d : ℕ) (ht : 0 < t) (y r : ℝ) :
    HasDerivAt (fun s => density t (onAxis d y s)) (FootCurvature.slope d t y r) r ∧
    HasDerivAt (fun s => deriv (lane d t y) s) (bend d t y r) r ∧
    HasDerivAt (fun D => density t (onAxis d D 1)) (edgeSlope d t y) y := by
  refine ⟨FootCurvature.first d ht y r,?_,tangent d ht y⟩
  simp_rw [(fun s => (FootCurvature.first d ht y s).deriv)]
  exact FootCurvature.second d ht y r

theorem edge (hd : 2 ≤ d) :
    let p := projection d
    (∀ t, 0 < t → edgeSlope d t p < 0 ∧ FootCurvature.slope d t p 1 = 0) ∧
    Tendsto (fun t => edgeSlope d t p / lane d t p 1) (𝓝[>] (0:ℝ))
      (𝓝 (-Sharp.totalDeficit (d+1) p)) := by
  refine ⟨fun t ht => ⟨edge_neg hd ht,?_⟩,edge_limit hd⟩
  obtain ⟨hp,hp'⟩ := projection_bounds hd
  rw [at_end d ht hp (by linarith),sub_self,zero_mul]

theorem acceleration (hd : 2 ≤ d) :
    let p := projection d
    Tendsto (fun t => t^2 * (bend d t p 1 / lane d t p 1)) (𝓝[>] (0:ℝ))
      (𝓝 (4*π^4*(d:ℝ) / (((d:ℝ)+1)^2*(d+2)))) := by
  have hh := bend_limit hd
  rw [show kappa d = 4*π^4*(d:ℝ) / (((d:ℝ)+1)^2*(d+2)) by
    unfold kappa FootCurvature.curvature
    ring] at hh
  exact hh

theorem critical_scale (hd : 2 ≤ d) :
    0 < FootCurvature.scale d ∧
    Tendsto (fun t => critical d t / t^2) (𝓝[>] (0:ℝ)) (𝓝 (FootCurvature.scale d)) :=
  ⟨scale_pos hd,critical_limit hd⟩

theorem derivative_test (hd : 2 ≤ d) (ht : 0 < t) (hw : 0 < w) :
    Tendsto (fun u => deriv (lane d t (projection d-u)) (1-w*u)/u) (𝓝[>] 0)
      (𝓝 (-edgeSlope d t (projection d) - w*bend d t (projection d) 1)) := by
  simp_rw [fun y r => (FootCurvature.first d ht y r).deriv]
  exact linear_limit hd ht hw

theorem endpoint_test (hd : 2 ≤ d) (ht : 0 < t) (hw : 0 < w) :
    Tendsto (fun u => (lane d t (projection d-u) 1 - lane d t (projection d-u) (1-w*u))
      / (w*u^2)) (𝓝[>] 0)
      (𝓝 (-edgeSlope d t (projection d) - w/2*bend d t (projection d) 1)) :=
  chord_limit hd ht hw

theorem local_widths (hd : 2 ≤ d) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < critical d t ∧
      ∃ δ ∈ Set.Ioo (0:ℝ) 1, ∃ a b : ℝ → ℝ,
        (∀ᶠ u in 𝓝[>] (0:ℝ), Pattern (jump d t u) (backwards d t u) δ (a u) (b u)) ∧
        Tendsto (fun u => a u/u) (𝓝[>] (0:ℝ)) (𝓝 (critical d t)) ∧
        Tendsto (fun u => b u/u) (𝓝[>] (0:ℝ)) (𝓝 (2*critical d t)) :=
  early_crossings hd

theorem unique {F G : ℝ → ℝ} {δ a b : ℝ} (h : Pattern F G δ a b) :
    0 < a ∧ a < b ∧ b < δ ∧
    ∀ v ∈ Set.Ioc 0 δ,
      (G v = 0 ↔ v = a) ∧ (F v = 0 ↔ v = b) ∧
      (0 < G v ↔ v < a) ∧ (0 < F v ↔ v < b) := by
  refine ⟨h.positive,h.ordered,h.inside,fun v hv => ⟨?_,?_,h.slopePos v hv,h.valuePos v hv⟩⟩
  · exact ⟨fun he => le_antisymm (le_of_not_gt fun h' => he.not_lt ((h.slopeNeg v hv).mpr h'))
      (le_of_not_gt fun h' => he.symm.not_lt ((h.slopePos v hv).mpr h')),
      fun he => he.symm ▸ h.slopeZero⟩
  exact ⟨fun he => le_antisymm (le_of_not_gt fun h' => he.not_lt ((h.valueNeg v hv).mpr h'))
    (le_of_not_gt fun h' => he.symm.not_lt ((h.valuePos v hv).mpr h')),
    fun he => he.symm ▸ h.valueZero⟩

#print axioms main
#print axioms weak
#print axioms times
#print axioms mixtures
#print axioms geometry
#print axioms coefficients
#print axioms radial
#print axioms edge
#print axioms acceleration
#print axioms critical_scale
#print axioms derivative_test
#print axioms endpoint_test
#print axioms local_widths
#print axioms unique

end
end WidthStatement
