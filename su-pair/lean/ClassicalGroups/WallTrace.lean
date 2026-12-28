/-
Extend the pair contribution through repeated angles.
-/
import ClassicalGroups.PairRotation

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions
open Geometric MatrixHeat

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}


def curvature (r : ℝ) := cos (π*r)/EdgeJets.cardinal r

theorem curvature_analytic : AnalyticAt ℝ curvature 0 :=
  (show AnalyticAt ℝ (fun r : ℝ => cos (π*r)) 0 by fun_prop).div
    EdgeJets.cardinal_analytic (by rw [EdgeJets.cardinal_zero];norm_num)

@[simp] theorem curv_zero : curvature 0 = 1 := by simp [curvature,EdgeJets.cardinal_zero]

@[simp] theorem curv_neg (r : ℝ) : curvature (-r) = curvature r := by
  simp [curvature,EdgeJets.cardinal]

theorem curv_deriv : deriv curvature 0 = 0 := by
  simpa [EdgeJets.J] using (EdgeJets.even_jet curvature_analytic curv_zero curv_neg).first

theorem point_cont (b : Fin n) : Continuous fun x : Vec n => (atPoint b x).val := by
  simp_rw [atPoint_val]
  exact (continuous_const (y := root n 1)).smul
    ((smooth_point n).continuous.comp (center_smooth n).continuous)

theorem rot_cont (b : Fin n) (t : ℝ) (z u : E n) (hu : u.1 = 0)
    (i j : Fin n) (h : i ≠ j) (c : ℂ) :
    Continuous (fun r : ℝ => Q b t (z+r • u) (rotation i j c)) := by
  have he (r : ℝ) : Q b t (z+r • u) (rotation i j c) =
      (square (MatrixHeat.field (Fin.pos b) (time t z.1))
        (atPoint b (z+r • u).2).val (rotation i j c)).re := by
    rw [square_space b (time_pos _ _) _ (tangent_rotate h c),Complex.ofReal_re,Q]
    simp [hu]
  simp_rw [he]
  exact Complex.continuous_re.comp ((square_cont (extend (Fin.pos b)
    (time_pos t z.1)).smooth (rotation i j c)).comp
      ((point_cont b).comp (by fun_prop : Continuous fun r : ℝ => (z+r • u).2)))

theorem rot_formula (hn : 3 ≤ n) (b : Fin n) (t : ℝ) (h : i ≠ j) (z : E n)
    (hh : ¬ Lattice.wall (gap i j z)) {c : ℂ} (hc : c * conj c = 1) :
    (2*π)^2 * Q b t z (rotation i j c) = 2 * (curvature (gap i j z) * (heat b t).A i j z) := by
  have hs : sin (π*gap i j z) ≠ 0 := hh
  have hp : π*gap i j z ≠ 0 := fun he => hs (by rw [he,sin_zero])
  rw [pair_Q hn b t h z hh hc,drift,sub_zero,curvature,EdgeJets.cardinal,sinc_of_ne_zero hp]
  field_simp

theorem rot_collision (hn : 3 ≤ n) (b : Fin n) (t : ℝ) (h : i ≠ j) (z : E n)
    (hh : gap i j z = 0) {c : ℂ} (hc : c * conj c = 1) :
    (2*π)^2 * Q b t z (rotation i j c) = 2 * (heat b t).A i j z := by
  have ha : Continuous (fun r : ℝ => (heat b t).A i j (z+r • column i)) :=
    ((heat b t).A_smooth _ _).continuous.comp (by fun_prop)
  have hr := rot_cont b t z (column i) rfl i j h c
  have he (x : ℝ) : gap i j (z+x • column i) = x := by
    rw [gap,sub_eq_zero] at hh
    simp [gap,column,ei,h.symm,hh]
  have hu : (fun r => (2*π)^2 * Q b t (z+r • column i) (rotation i j c)) =ᶠ[𝓝[≠] (0:ℝ)]
      fun r => 2 * (curvature r * (heat b t).A i j (z+r • column i)) := by
    filter_upwards [EdgeJets.punctured] with r hx
    rw [rot_formula hn b t h _ (by rw [he];exact hx.1) hc,he]
  have hd := tendsto_nhds_unique_of_eventuallyEq
    ((hr.const_mul ((2*π)^2)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (((curvature_analytic.continuousAt.mul ha.continuousAt).const_mul 2).tendsto.mono_left nhdsWithin_le_nhds) hu
  simpa using hd
end
end HeatKernel.FirstFoot.Branches
