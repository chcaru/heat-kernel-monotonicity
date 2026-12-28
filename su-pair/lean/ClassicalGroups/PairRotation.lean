/-
Identify the angular drift in the chosen normalization with an ambient Hessian entry.
-/
import ClassicalGroups.AngleSigns

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions
open Geometric MatrixHeat

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}


variable {x : Vec n} {X : Mat n}

theorem square_space (b : Fin n) (ht : 0 < t) (g : SU n) (hx : Tangent X) :
    Geometric.square (MatrixHeat.field (Fin.pos b) t) g.val X =
      (Transitions.second (space (Fin.pos b) t g) 0 X X : ℂ) := by
  rw [← space_line (Fin.pos b) ht g hx]
  unfold Geometric.square secondOn
  congr 2
  exact funext fun s => field_value _ ht (g * ray X hx.path s)

theorem angle_chart (b k : Fin n) (x : Vec n) : Weyl.chart b (angle k x) = angle k x := by
  ext i
  simp [Weyl.chart,angle_sum]

theorem angle_val (b k : Fin n) (x : Vec n) :
    point (angle k x) = (atPoint b x).val := by
  exact (atPoint_val k x).trans (atPoint_val b x).symm

theorem tangent_center (v : Vec n) (hn : 0 < n) : Tangent (generator (center v)) :=
  ⟨skew _,traceless.mpr (center_sum hn _)⟩

theorem D_heat (b : Fin n) (t : ℝ) (z : E n) (v : Vec n) :
    D ((0:ℝ),v) (heat b t).val z =
      (fderiv ℝ (MatrixHeat.field (Fin.pos b) (time t z.1)) (atPoint b z.2).val
        ((atPoint b z.2).val * generator (center v))).re := by
  let A := MatrixHeat.field (Fin.pos b) (time t z.1)
  let M := (atPoint b z.2).val
  let X := generator (center v)
  have hf : Differentiable ℝ A :=
    (extend (Fin.pos b) (time_pos t z.1)).smooth.differentiable (by norm_num)
  have ha := trajectory_deriv M X 0
  have he := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
    ((hf _).hasFDerivAt.comp_hasDerivAt 0 ha)
  rw [trajectory_zero] at he
  have hh := D_line (heat b t).smooth z ((0:ℝ),v)
  simp_rw [heat_line] at hh
  exact hh.unique he

theorem D_difference (b : Fin n) (t : ℝ) (z : E n) (i j : Fin n) :
    (heat b t).G i z - (heat b t).G j z =
      (fderiv ℝ (MatrixHeat.field (Fin.pos b) (time t z.1)) (atPoint b z.2).val
        ((atPoint b z.2).val * generator (Torus.unit i - Torus.unit j))).re := by
  have hv : ∑ k, (ei i - ei j) k = 0 := by
    simp [ei,sum_sub_distrib,Pi.single_apply]
  have he := D_heat b t z (ei i - ei j)
  rw [center_fix hv] at he
  rw [Family.G,Family.G,D,D,← map_sub,show column i - column j =
    ((0:ℝ),ei i - ei j) by simp [column]]
  exact he


def Q (b : Fin n) (t : ℝ) (z : E n) (X : Mat n) :=
  Transitions.second (space (Fin.pos b) (time t z.1) (atPoint b z.2)) 0 X X

theorem drift_gap (h : Triple i j k) (z : E n) :
    angle k z.2 i - angle k z.2 j = gap i j z := by
  simp [angle,Transitions.lift,Lattice.move,h.ik,h.jk,center,gap]

theorem pair_Q (hn : 3 ≤ n) (b : Fin n) (t : ℝ) (h : i ≠ j) (z : E n)
    (hh : ¬ Lattice.wall (gap i j z)) {c : ℂ} (hc : c * conj c = 1) :
    Q b t z (rotation i j c) =
      drift (gap i j z) 0 * (gap i j z * (heat b t).A i j z) := by
  obtain ⟨k,hk⟩ := third_index hn h
  have he := extend (Fin.pos b) (time_pos t z.1)
  have hu : ¬ Lattice.wall (Weyl.chart b (angle k z.2) i-Weyl.chart b (angle k z.2) j) := by
    rw [angle_chart,drift_gap hk];exact hh
  have hr := rotation_square b he (angle k z.2) h hu hc
  rw [← direction_add,direction_angular b he.smooth,chart_difference,angle_chart,angle_val b k,
    square_space b (time_pos _ _) _ (tangent_rotate h _),drift,drift_gap hk] at hr
  have hp := congrArg Complex.re hr
  rw [Complex.ofReal_re,Complex.re_ofReal_mul] at hp
  rw [Q,hp,drift,sub_zero,(heat b t).A_eq h,D_difference]
end
end HeatKernel.FirstFoot.Branches
