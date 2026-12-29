/-
Evenness and a local C² parametrix imply a uniform quadratic log error for the Gaussian walk.
-/
import PolarHeat.PoleExtension

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE MeasureTheory Metric Module Deck

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {X : Type} [MetricSpace X] {L : Submodule ℤ V}
    {M : LocalFlats X L} {T : Transvection M} {x : V}

attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite


variable {G : ℝ → V → ℝ} {H : ℝ × V → ℝ} {C : NNReal} {U : Set (ℝ × V)}

lemma taylor_ball (hd : ∀ z ∈ U, DifferentiableAt ℝ H z)
    (hl : LipschitzOnWith C (fderiv ℝ H) U) {z u : ℝ × V}
    (hb : closedBall z ‖u‖ ⊆ U) :
    |H (z+u) - H z - fderiv ℝ H z u| ≤ C * ‖u‖ ^ 2 := by
  let A := fderiv ℝ H z
  have hz := mem_closedBall_self (x := z) (norm_nonneg u)
  have hu : z+u ∈ closedBall z ‖u‖ := by simp
  have hd' (y) (hy : y ∈ closedBall z ‖u‖) :=
    (hd y (hb hy)).hasFDerivAt.sub A.hasFDerivAt
  have h' (y) (hy : y ∈ closedBall z ‖u‖) :
      ‖fderiv ℝ H y - A‖ ≤ C * ‖u‖ := by
    have hi := hl.dist_le_mul _ (hb hy) _ (hb hz)
    rw [dist_eq_norm] at hi
    exact hi.trans (mul_le_mul_of_nonneg_left hy (by positivity))
  have h := (convex_closedBall z ‖u‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun y hy => (hd' y hy).hasFDerivWithinAt) h' hz hu
  simp only [Pi.sub_apply,map_add,add_sub_cancel_left,Real.norm_eq_abs] at h
  rw [show H (z+u) - H z - fderiv ℝ H z u =
    H (z+u) - (A z + A u) - (H z - A z) by unfold A; ring, sq, ← mul_assoc]
  exact h

lemma DiagonalExtension.quadratic (h : DiagonalExtension G)
    (ev : ∀ t, 0 < t → Function.Even (G t)) :
    ∃ B r : ℝ, 0 < B ∧ 0 < r ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x, ‖x‖ ≤ r →
      |log (G t x) - log (G t 0) + ‖x‖^2/(4*t)| ≤ B * ‖x‖^2 := by
  obtain ⟨H,c,hd,he⟩ := h
  obtain ⟨C,U,hU,hC⟩ := (hd.fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff_ball.mp
    (((hd.eventually (by norm_num)).and he).and
      (show ∀ᶠ z in 𝓝 (0:ℝ × V), z ∈ U from hU))
  have hl := hC.mono (show ball (0:ℝ × V) r ⊆ U from fun _ hz => (h _ hz).2)
  have hd' (z) (hz : z ∈ ball (0:ℝ × V) r) := (h _ hz).1.1.differentiableAt (by norm_num)
  refine ⟨C+1,r/3,by positivity,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show 0 < r/3 by positivity))] with t ht ht' x hx
  change 0 < t at ht
  change t < r/3 at ht'
  have hm (v : V) (hv : ‖v‖ ≤ r/3) : closedBall (t,(0:V)) ‖((0:ℝ),v)‖ ⊆ ball 0 r := by
    intro y hy
    apply lt_of_le_of_lt (dist_triangle y (t,(0:V)) 0)
    apply lt_of_le_of_lt (add_le_add_left (mem_closedBall.mp hy) _)
    simp only [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg v),dist_zero_right,
      max_eq_left ht.le,Real.norm_of_nonneg ht.le]
    linarith
  have hb (v : V) (hv : ‖v‖ ≤ r/3) := taylor_ball hd' hl (hm v hv)
  have eq (v : V) (hv : ‖v‖ ≤ r/3) : H (t,v) =
      log (G t v) + ‖v‖^2/(4*t) - c t := by
    have ha : (t,v) ∈ closedBall (t,(0:V)) ‖((0:ℝ),v)‖ := by
      simp [Prod.norm_def,Prod.dist_eq]
    exact (h _ (hm v hv ha)).1.2 ht
  have h₁ := hb x hx
  have hn : ‖-x‖ ≤ r/3 := by simpa
  have h₂ := hb (-x) hn
  rw [show ((0:ℝ),-x) = -((0:ℝ),x) by simp,map_neg,norm_neg,
    show -((0:ℝ),x) = (0,-x) by simp] at h₂
  have z := eq 0 (by simp; linarith)
  simp only [Prod.mk_add_mk,add_zero,zero_add,eq x hx,eq _ hn,z,
    Prod.norm_def,norm_neg,norm_zero,max_eq_right (norm_nonneg _),ev t ht x,zero_pow (by decide : 2 ≠ 0),
    zero_div,abs_le] at h₁ h₂
  rw [abs_le]
  constructor <;> linarith [sq_nonneg ‖x‖]
end
end PolarHeat
