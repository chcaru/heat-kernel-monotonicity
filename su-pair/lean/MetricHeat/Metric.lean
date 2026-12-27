/-
The actual Gram matrix of the coordinate velocities, for the same
inner product as in the length theorem. It is even by inversion and
does not depend on the base point. In particular the first derivatives
of the metric density and inverse contribute nothing at the center.
-/
import MetricHeat.Density
import MetricHeat.Velocity

open Finset Filter Matrix
open scoped Topology Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.MetricHeat
noncomputable section
open Turns Geometric

variable {n : ℕ}

variable {d : ℕ} {B : Fin d → Mat n}

def dot (X Y : Mat n) : ℝ := (star X * Y).trace.re

theorem dot_self (X : Mat n) : dot X X = speedSq X := (speed_trace X).symm

theorem dot_left (g : SU n) (X Y : Mat n) : dot (g.val * X) (g.val * Y) = dot X Y := by
  rw [dot,dot,star_mul,← mul_assoc,mul_assoc (star X),left_unit,mul_one]

theorem dot_adjoint (X Y : Mat n) : dot (-star X) (-star Y) = dot X Y := by
  rw [dot,dot,star_neg,star_star,neg_mul_neg,trace_mul_comm]
  have he (A : Mat n) : (star A).trace.re = A.trace.re := by
    rw [star_eq_conjTranspose,trace_conjTranspose,Complex.star_def,Complex.conj_re]
  rw [← he (star Y * X),star_mul,star_star]

theorem dot_tangent {X : Mat n} (hX : Tangent X) (Y : Mat n) :
    dot X Y = pairing X Y := by
  rw [dot,hX.1,neg_mul,trace_neg]
  rfl

def Axes.metric (h : Axes B) (g : SU n) (x : Params d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => dot (h.column g x i) (h.column g x j)

theorem Axes.metric_center (h : Axes B) (g : SU n) : h.metric g 0 = 1 := by
  ext i j
  rw [Axes.metric,of_apply,h.column_center,h.column_center,dot_left,dot_tangent (h.tangent i),
    h.gram,one_apply]

theorem Axes.metric_translate (h : Axes B) (g : SU n) (x : Params d) :
    h.metric g x = h.metric 1 x := by
  ext i j
  rw [Axes.metric,Axes.metric,of_apply,of_apply,h.column_translate g,h.column_translate g,dot_left]

theorem Axes.metric_even (h : Axes B) (g : SU n) (x : Params d) :
    h.metric g (-x) = h.metric g x := by
  rw [h.metric_translate g,h.metric_translate g x]
  ext i j
  simp only [Axes.metric,of_apply,h.column_adjoint,dot_adjoint]

theorem Axes.metric_diff (h : Axes B) (g : SU n) (i j : Fin d) :
    Differentiable ℝ (fun x => h.metric g x i j) := by
  have ht := (traceLinearMap (Fin n) ℝ ℂ).toContinuousLinearMap.differentiable
  exact Complex.reCLM.differentiable.comp (ht.comp ((h.column_diff g i).star.mul
      (h.column_diff g j)))

theorem Axes.det_positive (h : Axes B) (g : SU n) :
    ∀ᶠ x in 𝓝 (0 : Params d), 0 < (h.metric g x).det := by
  have hm : Continuous (h.metric g) :=
    continuous_matrix fun i j => (h.metric_diff g i j).continuous
  have ht : 0 < (h.metric g 0).det := by rw [h.metric_center,det_one]; exact zero_lt_one
  exact hm.matrix_det.continuousAt.eventually (lt_mem_nhds ht)

theorem Axes.flux_derivative (h : Axes B) (g : SU n) (u : Params d) (i j : Fin d) :
    HasDerivAt (fun s : ℝ => densityInv (h.metric g (s • u)) i j) 0 0 := by
  apply densityInv_deriv (A := fun s => h.metric g (s • u))
  · intro k l
    exact (h.metric_diff g k l _).comp 0 ((hasDerivAt_id' (0:ℝ)).smul_const u).differentiableAt
  · rw [zero_smul,h.metric_center]
  intro s
  rw [neg_smul,h.metric_even]

end
end HeatKernel.FirstFoot.MetricHeat
