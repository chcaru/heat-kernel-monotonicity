/-
The angular coordinate chart and its first two derivatives along
straight lines, expressed by matrix exponentials.
-/
import FirstFoot.GeometricJet

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Geometric
noncomputable section

open Turns Weyl Torus
open Wronskians
open Complex (I)
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {t : ℝ} {u : Vec n}

def angular (b : Fin n) (F : Mat n → ℂ) (x : Vec n) := F (point (chart b x))

theorem chart_smooth (b : Fin n) : ContDiff ℝ 2 (chart b) := by
  apply contDiff_pi.mpr
  intro i
  simp only [chart]
  split <;> fun_prop

theorem point_smooth : ContDiff ℝ 2 (point (n := n)) := by
  let d := (Matrix.diagonalLinearMap (Fin n) ℝ ℂ).toContinuousLinearMap
  have h : ContDiff ℝ 2 (fun x : Vec n => Turns.phase ∘ x) := by
    apply contDiff_pi.mpr
    intro i
    simp only [Function.comp_apply,Turns.phase]
    have hc : ContDiff ℝ 2 (fun a : ℝ => (a:ℂ)) := Complex.ofRealCLM.contDiff
    exact ((hc.comp (contDiff_apply ℝ ℝ i)).mul contDiff_const).cexp
  exact d.contDiff.comp h

theorem angular_smooth (b : Fin n) {F : Mat n → ℂ} (hf : ContDiff ℝ 2 F) :
    ContDiff ℝ 2 (angular b F) :=
  hf.comp (point_smooth.comp (chart_smooth b))

theorem chart_line (b : Fin n) (v x : Vec n) (s : ℝ) :
    chart b (s • v + x) = chart b x + s • chart b v := by
  funext i
  simp only [chart,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum]
  split <;> ring

theorem point_line (b : Fin n) (v x : Vec n) (s : ℝ) :
    point (chart b (s • v + x)) = trajectory (point (chart b x)) (generator (chart b v)) s := by
  rw [chart_line,point_add,trajectory,← generator_smul,exponential]

theorem direction_angular (b : Fin n) {F : Mat n → ℂ} (hf : ContDiff ℝ 2 F) (v x : Vec n) :
    direction v (angular b F) x =
      fderiv ℝ F (point (chart b x)) (point (chart b x) * generator (chart b v)) := by
  have hd := along ((angular_smooth b hf).of_le (by norm_num)) v x 0
  have he := ((hf.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt 0
    (trajectory_deriv (point (chart b x)) (generator (chart b v)) 0)
  simp only [zero_smul,zero_add] at hd
  have heq : (fun s : ℝ => angular b F (s • v + x)) =
      F ∘ trajectory (point (chart b x)) (generator (chart b v)) := by
    funext s
    rw [angular,point_line]; rfl
  rw [heq] at hd
  simpa only [trajectory_zero] using hd.unique he

theorem direction_add (f : Vec n → ℂ) (v w x : Vec n) :
    direction (v-w) f x = direction v f x - direction w f x := by
  simp only [direction,map_sub]

theorem chart_difference (b i j : Fin n) :
    chart b (unit i - unit j) = unit i - unit j := by
  apply chart_fixed
  simp [unit,sum_sub_distrib]

end
end HeatKernel.FirstFoot.Geometric
