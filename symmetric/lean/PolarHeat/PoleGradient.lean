/-
Quadratic logarithmic error and the local Lipschitz estimate for corrected gradients.
-/
import PolarHeat.LogControl
import PolarHeat.PoleControl

open Filter Metric Real
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open Geometry

variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    {G V F : ℝ → D → ℝ} {d t : ℝ} {b : ℕ} {x : D}

namespace LogControl
variable (h : LogControl G)

lemma remainder {f : D → ℝ} {r B : ℝ} (hx : ‖x‖ ≤ r) (hB : 0 ≤ B)
    (hd : ∀ y ∈ closedBall (0:D) r, DifferentiableAt ℝ f y)
    (hl : ∀ y ∈ closedBall (0:D) r, ∀ z ∈ closedBall (0:D) r,
      ‖fderiv ℝ f y - fderiv ℝ f z‖ ≤ B * ‖y-z‖) :
    |f x - f 0 - fderiv ℝ f 0 x| ≤ B * ‖x‖^2 := by
  let A := fderiv ℝ f 0
  have h₀ := mem_closedBall_self (x := (0:D)) (norm_nonneg x)
  have h₁ : x ∈ closedBall (0:D) ‖x‖ := by simp
  have hb := closedBall_subset_closedBall (x := (0:D)) hx
  have ha (y) (hy : y ∈ closedBall (0:D) ‖x‖) : ‖fderiv ℝ f y - A‖ ≤ B * ‖x‖ := by
    refine (hl y (hb hy) 0 (hb h₀)).trans (mul_le_mul_of_nonneg_left ?_ hB)
    simpa [mem_closedBall] using hy
  have hh := (convex_closedBall (0:D) ‖x‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun y hy => ((hd y (hb hy)).hasFDerivAt.sub A.hasFDerivAt).hasFDerivWithinAt)
    ha h₀ h₁
  simp only [Pi.sub_apply,A,map_zero,sub_zero,Real.norm_eq_abs] at hh
  rwa [sub_right_comm,sq,← mul_assoc]

theorem quadratic (ev : ∀ t, 0 < t → Function.Even (G t)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x, ‖x‖ ≤ h.r →
      |log (G t x) - log (G t 0) + ‖x‖^2/(4*t)| ≤ h.B * ‖x‖^2 := by
  filter_upwards [h.data,self_mem_nhdsWithin] with s hs ht y hy
  have ha (x) (hx : ‖x‖ ≤ h.r) := remainder hx h.positive.le
    (fun _ hz => (hs.1 _ hz).1) hs.2
  have he (x) (hx : ‖x‖ ≤ h.r) := (hs.1 x (by simpa [mem_closedBall] using hx)).2.self_of_nhds
  have hn : ‖-y‖ ≤ h.r := by simpa
  have h₁ := ha y hy
  have h₂ := ha (-y) hn
  have h₀ := he 0 (by simpa using h.radius.le)
  simp only [he y hy,he (-y) hn,h₀,map_neg,norm_neg,norm_zero,ev s ht y,
    zero_pow (by decide : 2 ≠ 0),zero_div,abs_le] at h₁ h₂
  rw [abs_le]
  constructor <;> linarith

end LogControl
end
end PolarHeat.Riemann

open Filter Metric Real
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open Geometry

variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    {G V F : ℝ → D → ℝ} {d t : ℝ} {b : ℕ} {x : D}

namespace LogControl
variable (h : LogControl G)

open PDE

lemma slope {f : D → ℝ} {c : ℝ} (hd : DifferentiableAt ℝ f x)
    (he : ∀ᶠ y in 𝓝 x, f y = log (G t y) + ‖y‖^2/(4*t) + c)
    (hg : DifferentiableAt ℝ (G t) x) (hp : 0 < G t x) (v : D) :
    PDE.correction G t x v = fderiv ℝ f x v := by
  have hu : HasDerivAt (fun s : ℝ => x+s • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have h₁ := (fixed_line hg v).log (by simpa using hp.ne')
  have h₂ := (h₁.add ((hu.inner ℝ hu).div_const (4*t))).add_const c
  have hi : Tendsto (fun s : ℝ => x+s • v) (𝓝 0) (𝓝 x) := by simpa using! hu.continuousAt.tendsto
  have h₃ := h₂.unique ((fixed_line hd v).congr_of_eventuallyEq (by
    filter_upwards [hi.eventually he] with u h
    simp only [Pi.add_apply,h,real_inner_self_eq_norm_sq]))
  simp only [zero_smul,add_zero,real_inner_comm x v] at h₃
  rw [← h₃,PDE.correction,real_inner_comm x v]
  ring

theorem near (hg : ∀ s, 0 < s → Differentiable ℝ (G s))
    (hp : ∀ s, 0 < s → ∀ y, 0 < G s y) : NearSource G h.r := by
  intro v
  refine ⟨h.B * ‖v‖,mul_nonneg h.positive.le (norm_nonneg _),?_⟩
  filter_upwards [h.data,self_mem_nhdsWithin] with s hs ht y hy z hz
  have hi (x) (hx : ‖x‖ ≤ h.r) : x ∈ closedBall (0:D) h.r := by simpa [mem_closedBall]
  have he (x) (hx : ‖x‖ ≤ h.r) :=
    slope (hs.1 _ (hi x hx)).1 (hs.1 _ (hi x hx)).2 (hg s ht x) (hp s ht x) v
  rw [he y hy,he z hz,← _root_.sub_apply,← Real.norm_eq_abs,mul_right_comm]
  exact (ContinuousLinearMap.le_opNorm ..).trans
    (mul_le_mul_of_nonneg_right (hs.2 _ (hi y hy) _ (hi z hz)) (norm_nonneg _))

end LogControl
end
end PolarHeat.Riemann
