/-
Linearity and the annihilation of constants for the chart Laplacian.
-/
import PolarHeat.MetricContraction
import PolarHeat.SmoothLaplacian

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {g : E → Form E} {x : E} {z : E × E}

variable {G : Form E} {ι : Type} [Fintype ι] {a : ι → E}
    {f u v : E → ℝ}

theorem delta_sub (g : E → Form E) (hf : ContDiffAt ℝ 2 f x) (hu : ContDiffAt ℝ 2 u x) :
    delta g (f-u) x = delta g f x - delta g u x := by
  simp only [delta,pair,cov_apply,Riemann.second_sub hf hu,
    fderiv_sub (hf.differentiableAt (by decide)) (hu.differentiableAt (by decide)),
    map_sub,_root_.sub_apply,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem delta_add (g : E → Form E) (hf : ContDiffAt ℝ 2 f x) (hu : ContDiffAt ℝ 2 u x) :
    delta g (fun y => f y + u y) x = delta g f x + delta g u x := by
  have he := delta_sub g (hf.add hu) hu
  rw [show (fun x => f x + u x) - u = f by ext x; simp] at he
  exact (eq_sub_iff_add_eq.mp he).symm

theorem delta_smul (g : E → Form E) (hf : ContDiffAt ℝ 2 f x) (c : ℝ) :
    delta g (fun y => c * f y) x = c * delta g f x := by
  change delta g (c • f) x = _
  simp only [delta,pair,cov_apply,Riemann.second_scalar hf,
    fderiv_const_smul (hf.differentiableAt (by decide)),map_smul,_root_.smul_apply,
    smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem delta_const (g : E → Form E) (x : E) (c : ℝ) : delta g (fun _ => c) x = 0 := by
  simp [delta,pair,cov_apply,second]
end
end PolarHeat.Geometry
