/-
A common trajectory at the selected coefficient, with the first chart definitionally unchanged.
-/
import FirstFoot.SlideField
import FirstFoot.FirstSpeed

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

variable {n p : ℕ} {T : ℝ}

theorem Trajectory.labels_zero (m : Trajectory n) : m.labels 0 = m := by
  have he (f : ℤ → ℝ) : FirstFoot.slide 0 f = f := by funext i; simp [FirstFoot.slide]
  cases m
  simp [Trajectory.labels,he]

namespace Motion

variable (m : Motion n (p+1))

def chart : Trajectory n :=
  match p with
  | 0 => m.trajectory
  | k+1 => m.trajectory.labels (↑(k+1:ℕ))

theorem chart_eq : m.chart = m.trajectory.labels p := by
  cases p with
  | zero => exact m.trajectory.labels_zero.symm
  | succ k => rfl

theorem chart_X (T : ℝ) : m.chart.X T = m.localX T := by
  rw [m.chart_eq]; rfl

theorem chart_v (T : ℝ) : m.chart.v T = m.localV T := by
  rw [m.chart_eq]; rfl

theorem chart_row (T : ℝ) (ht : 0 < T) : PeriodRow n T (m.chart.X T) :=
  ⟨m.chart.row T ht,m.degree⟩

theorem chart_range (ht : 0 < T) : CenterRange (m.chart.X T) 1 1 (farLabel n) := by
  apply (m.chart_row T ht).first_range
  rw [m.chart_X]
  exact m.local_fold ht (by decide) (by decide)

theorem chart_speed (ht : 0 < T) : 2*m.turn.val < pairCenter (m.chart.v T) 1 1 := by
  rw [m.chart_v]
  exact m.local_speed ht

end Motion

end
end HeatKernel.FirstFoot
