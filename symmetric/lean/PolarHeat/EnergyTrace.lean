/-
The pointwise classical Dirichlet integrand in the Laplacian square rule.
-/
import PolarHeat.SmoothLaplacian
import PolarHeat.SecondRules

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

lemma directional {u : E → ℝ} {z : E} (h : ContDiffAt ℝ 2 u z) (v : E) :
    HasDerivAt (fun t : ℝ => fderiv ℝ u (z + t • v) v) (second u z v v) 0 := by
  have hd : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z
  have hs := ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have he := (hs.comp_hasDerivAt_of_eq 0 hd (by simp)).clm_apply (hasDerivAt_const (0 : ℝ) v)
  simpa only [Function.comp_def, map_zero, add_zero, second] using! he

lemma second_square {u : E → ℝ} {z : E} (h : ContDiffAt ℝ 2 u z) (v : E) :
    second (fun y => u y * u y) z v v = 2 * u z * second u z v v +
      2 * (fderiv ℝ u z v)^2 := by
  have hd := ((fixed_line (h.differentiableAt (by norm_num)) v).mul (directional h v)).const_mul 2
  simp only [zero_smul, add_zero] at hd
  refine (directional (h.mul h) v).unique ((hd.congr_deriv ?_).congr_of_eventuallyEq ?_)
  · ring
  have ht : Tendsto (fun t : ℝ => z + t • v) (𝓝 0) (𝓝 z) := by
    simpa using (tendsto_const_nhds (x := z)).add ((tendsto_id (x := 𝓝 (0:ℝ))).smul_const v)
  filter_upwards [ht.eventually (h.eventually (by norm_num))] with t hh
  have hm := hh.differentiableAt (by norm_num)
  rw [fixed_mul hm hm,two_mul]
  rfl

variable (E) [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

def energy (f : X → ℝ) (x : X) :=
  ∑ i, (fderiv ℝ (inChart E f x) (chartAt E x x) (frame E x i))^2

variable {E} {f : X → ℝ}

variable (E) in
lemma energy_nonneg (f : X → ℝ) (x : X) :
    0 ≤ energy E f x := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem laplacian_square (hf : Twice E f) (x : X) :
    laplacian E (fun y => f y * f y) x = 2 * f x * laplacian E f x + 2 * energy E f x := by
  have hz : inChart E f x (chartAt E x x) = f x := by
    rw [inChart,(chartAt E x).left_inv (mem_chart_source E _)]
  simp only [laplacian,energy,show inChart E (fun y => f y * f y) x =
    fun z => inChart E f x z * inChart E f x z from rfl,second_square (hf x),
    fixed_mul ((hf x).differentiableAt (by norm_num)) ((hf x).differentiableAt (by norm_num)),
    hz,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_sub,Finset.mul_sum]
  rw [add_sub_right_comm]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  ring
end
end PolarHeat.Riemann
