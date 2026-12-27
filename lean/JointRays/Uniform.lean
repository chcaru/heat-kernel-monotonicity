/-
Use the endpoint lower bound, the balance of the measures and
the curvature estimate on the last strip of the rays. The width
constant and the normalized derivative are uniform over the family.
-/
import JointRays.Minorant

open Filter Real MeasureTheory
open scoped Topology Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.JointRays
noncomputable section

open Turns (Mat SU)
open Weyl (density)
open MatrixHeat (heat heat_pos)
open MetricHeat CommonRay SmallRanks

variable {n d : ℕ} {ν μ : Measure ℝ} {a b t C : ℝ}

variable {ι : Type} {m : ι → Measure ℝ}

theorem joint_endpoint (hd : 2 ≤ d) (ha : 0 < a) (hb : 0 < b) (hc : 0 < C)
    (h : Light d b) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ y in 𝓝[<] (projection d),
      ∀ ν, Admissible (d+2) ν → Balance (d+2) b a C ν →
      A * (projection d-y) * mass (d+2) b ν ≤
        meanSpeed (by omega) ν (axis d y) (endpoint d y) := by
  obtain ⟨B,hB,h₁⟩ := minorant hd hb ha h
  obtain ⟨hp,hp'⟩ := projection_bounds hd
  have he : 0 < B/(2*C) := by positivity
  refine ⟨_,he,?_⟩
  filter_upwards [h₁ _ he,Ioo_mem_nhdsLT hp] with y hy hh
  intro ν hν h'
  have hy' : y ∈ Set.Ioo (0:ℝ) 1 := ⟨hh.1,hh.2.trans (by linarith)⟩
  exact integrate_bound hν hb hc h' hB (sub_nonneg.mpr hh.2.le)
    (speed_integrable (by omega) hν (axis_tangent d y) (endpoint_ne d hy')) hy

theorem joint_strip (hd : 2 ≤ d) (ha : 0 < a) (hb : 0 < b) (hc : 0 < C)
    (h : Light d b ∧ Curved d b) (hν : ∀ i, Admissible (d+2) (m i))
    (he : ∀ i, Balance (d+2) b a C (m i)) :
    Terminal d (fun i => mixture (m i)) (fun i => mass (d+2) b (m i)) := by
  obtain ⟨A,hA,h₁⟩ := joint_endpoint hd ha hb hc h.1
  obtain ⟨M,hM,l,hl,h₂⟩ := h.2
  obtain ⟨hp,hp'⟩ := projection_bounds hd
  refine triangular hd (fun i => mass_pos (hν i) hb) hl hA hM ?_
  filter_upwards [h₁,h₂,Ioo_mem_nhdsLT hp] with y hy hl' hh
  intro i r hr
  have hy' : y ∈ Set.Ioo (0:ℝ) 1 := ⟨hh.1,hh.2.trans (by linarith)⟩
  have hv := mean_loss d (hν i) hr.2 hy' (onAxis_ne d hy' ⟨hl.1.trans_le hr.1,hr.2⟩)
    (((hν i).moment b hb).const_mul M)
    (fun t ht s hs => hl' s ⟨hr.1.trans hs.1,hs.2⟩ t ht)
  rw [integral_const_mul] at hv
  have hn := hy _ (hν i) (he i)
  unfold mass at hn ⊢
  linarith

theorem affine {F G : ι → SU (d+2) → ℝ} {w R : ι → ℝ}
    (h : Terminal d F w) (hw : ∀ i, 0 < w i) (hr : ∀ i, 0 < R i)
    (he : ∀ i, ∃ c : ℝ, ∀ x, x ≠ 1 → G i x = R i * F i x + c) :
    Terminal d G (fun i => R i * w i) := by
  obtain ⟨A,hA,B,hB,hh⟩ := h
  refine ⟨A,hA,B,hB,?_⟩
  filter_upwards [hh,self_mem_nhdsWithin] with y hy hp
  refine ⟨hy.1,hy.2.1,fun i r h' => ?_⟩
  obtain ⟨c,hc⟩ := he i
  have hd := hy.2.2 i r h'
  have hj := (mul_pos (mul_pos hA (sub_pos.mpr (Set.mem_Iio.mp hp))) (hw i)).trans_le hd
  have ht := ((differentiableAt_of_deriv_ne_zero hj.ne').hasDerivAt.const_mul (R i)).add_const c
  have hn := (ray_cont (axis_tangent d y).path).continuousAt.eventually_ne
    (onAxis_ne d hy.1 ⟨hy.2.1.trans_le h'.1,h'.2⟩)
  have he' : (fun s => G i (onAxis d y s)) =ᶠ[𝓝 r] fun s => R i * F i (onAxis d y s) + c :=
    hn.mono (fun _ hs => hc _ hs)
  rw [(ht.congr_of_eventuallyEq he').deriv,mul_left_comm _ (R i)]
  exact mul_le_mul_of_nonneg_left hd (hr i).le

end
end HeatKernel.FirstFoot.JointRays
