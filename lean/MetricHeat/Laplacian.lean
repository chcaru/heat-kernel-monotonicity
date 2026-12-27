/-
The coordinate Laplace–Beltrami operator in divergence form. All metric
entries are obtained by differentiating the exponential chart. The
special form at its center is a consequence of the metric calculation.
-/
import MetricHeat.Metric
import MetricHeat.Partials
import MetricHeat.Extension
import MatrixHeat.Equation

open Finset Filter Matrix
open scoped Topology Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.MetricHeat
noncomputable section
open Turns Geometric

variable {n : ℕ}

variable {d : ℕ} {B : Fin d → Mat n}

/-- The local divergence formula at zero. Index i specifies both the component
of the flux and the direction of differentiation. -/
def divGrad (G : Params d → Matrix (Fin d) (Fin d) ℝ) (F : Params d → ℝ) :=
  (Real.sqrt (G 0).det)⁻¹ *
    ∑ i, deriv (fun s : ℝ => ∑ j,
      densityInv (G (s • direction i)) i j * slope F j (s • direction i)) 0

def Axes.beltrami (h : Axes B) (f : SU n → ℝ) (g : SU n) :=
  divGrad (h.metric g) (fun x => f (h.patch g x))

theorem Axes.component (h : Axes B) (g : SU n) {F : Params d → ℝ}
    (hf : ContDiffAt ℝ 2 F 0) (i : Fin d) :
    HasDerivAt (fun s : ℝ => ∑ j,
        densityInv (h.metric g (s • direction i)) i j * slope F j (s • direction i))
      (deriv (fun s : ℝ => slope F i (s • direction i)) 0) 0 := by
  have hd := HasDerivAt.fun_sum (u := univ) (fun j (_ : j ∈ univ) =>
    (h.flux_derivative g (direction i) i j).mul (slope_along hf i j).hasDerivAt)
  simpa [h.metric_center,densityInv_one,ite_mul] using hd

theorem Axes.contract (h : Axes B) (g : SU n) {F : Params d → ℝ}
    (hf : ContDiffAt ℝ 2 F 0) :
    divGrad (h.metric g) F = ∑ i, deriv (fun s : ℝ => slope F i (s • direction i)) 0 := by
  rw [divGrad,h.metric_center,det_one,Real.sqrt_one,inv_one,one_mul]
  exact sum_congr rfl fun i _ => (h.component g hf i).deriv

/-- Equality with the actual matrix generator, on every locally C² function. -/
theorem Axes.beltrami_eq (h : Axes B) {f : SU n → ℝ}
    (hf : h.Regular f) (g : SU n) :
    h.beltrami f g = MatrixHeat.rate h.toFrame f g := by
  rw [Axes.beltrami,h.contract g (hf g),MatrixHeat.rate,Frame.operator,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  have hd := slope_complex (hf g) i
  simp only [h.patch_line] at hd
  rw [hd,Complex.ofReal_re]

theorem Axes.all_frames (h : Axes B) (hn : 0 < n) {f : SU n → ℝ}
    (hf : h.Regular f) {ι : Type} [Fintype ι] {Y : ι → Mat n} (hY : Frame Y) (g : SU n) :
    h.beltrami f g = MatrixHeat.rate hY f g := by
  obtain ⟨G,hg,he⟩ := (h.regular_iff hn f).mp hf
  let b : Fin n := ⟨0,hn⟩
  rw [h.beltrami_eq hf,MatrixHeat.rate,MatrixHeat.rate,
    MatrixHeat.operator_lift h.toFrame b hg he,MatrixHeat.operator_lift hY b hg he]

end
end HeatKernel.FirstFoot.MetricHeat
