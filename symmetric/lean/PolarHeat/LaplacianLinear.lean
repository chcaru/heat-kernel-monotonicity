/-
Linearity identities for the coordinate Laplacian.
-/
import PolarHeat.IntrinsicLaplacian

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

variable {f g : X → ℝ}

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)] in
lemma Twice.sub (hf : Twice E f) (hg : Twice E g) : Twice E (fun x => f x - g x) :=
  fun x => (hf x).sub (hg x)

omit [FiniteDimensional ℝ E] in
lemma second_sub {u v : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x)
    (a b : E) : second (u-v) x a b = second u x a b - second v x a b := by
  have he : fderiv ℝ (u-v) =ᶠ[𝓝 x] fderiv ℝ u - fderiv ℝ v := by
    filter_upwards [hu.eventually (by norm_num),hv.eventually (by norm_num)] with y hy hz
    exact fderiv_sub (hy.differentiableAt (by norm_num)) (hz.differentiableAt (by norm_num))
  rw [second,he.fderiv_eq,fderiv_sub
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    ((hv.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)]
  rfl

lemma laplacian_sub (hf : Twice E f) (hg : Twice E g) (x : X) :
    laplacian E (fun y => f y - g y) x = laplacian E f x - laplacian E g x := by
  simp only [laplacian,show inChart E (fun y => f y - g y) x =
      inChart E f x - inChart E g x from rfl,second_sub (hf x) (hg x),
    fderiv_sub ((hf x).differentiableAt (by norm_num)) ((hg x).differentiableAt (by norm_num)),
    sub_apply,mul_sub,Finset.sum_sub_distrib]
  ring

lemma laplacian_const (c : ℝ) (x : X) : laplacian E (fun _ => c) x = 0 := by
  unfold laplacian inChart second
  simp

end
end PolarHeat.Riemann
