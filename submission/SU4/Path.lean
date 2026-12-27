/-
Identify the actual ray from the diagonal entries. The interval uses
fractions of its full length, so the speed enters the distance formula.
-/
import SU4.Question
import SU4.Frequency
import ReviewAnswers

open Real Finset Filter
open scoped Topology Matrix.Norms.L2Operator

namespace HeatKernel.FirstFoot.Witness
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling
open Turns Weyl MatrixHeat CommonRay


open MetricHeat Geometric
open Review.Geodesic

def path (s : ℝ) : G 4 := onAxis 2 (1/4) s

lemma path_turns (s : ℝ) : s • Radial.lift 2 (1/4) = turns s := by
  ext i
  fin_cases i
  · change s * (1/4-Radial.center 2 (1/4)) = -s/16
    norm_num [Radial.center]
    ring
  · change s * (1-Radial.center 2 (1/4)) = 11*s/16
    norm_num [Radial.center]
    ring
  all_goals
    change s * (-Radial.center 2 (1/4)) = -5*s/16
    norm_num [Radial.center]
    ring

lemma path_point (s : ℝ) : (path s).val = point (turns s) := by
  rw [path,onAxis_val,path_turns]

lemma length_formula : reach 2 (1/4) = 2*π*Real.sqrt (43/64) := by
  have he : Radial.lift 2 (1/4) = turns 1 := by
    simpa only [one_smul] using path_turns 1
  rw [reach,CommonRay.axis,square_cost,he,
    show (∑ i, (turns 1 i)^2) = 43/64 by norm_num [turns,Fin.sum_univ_succ],
    Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]

theorem path_geometry : Review.Four.explicitRay path := by
  have hn : 0 < 4 := by decide
  obtain ⟨B,h⟩ := coordinates_exist hn
  have hy : (1/4:ℝ) ∈ Set.Ioo 0 1 := by norm_num
  obtain ⟨hp,ha⟩ := axis_segment (d := 2) h hy
  refine ⟨?_,?_,?_⟩
  · have he := (ha 1).1
    simp only [zero_div,one_mul] at he
    exact he
  · intro s u
    rw [path_point,point]
    congr 1
    funext i
    change Turns.phase (turns s i) = Turns.phase (s*u i/16)
    congr 1
    fin_cases i <;> norm_num [turns,u] <;> ring
  intro a x y hx hxy hy
  let R := reach 2 (1/4)
  have h₁ : 0 ≤ x*R := mul_nonneg hx hp.le
  have h₂ : x*R ≤ y*R := mul_le_mul_of_nonneg_right hxy hp.le
  have h₃ : y*R ≤ R := mul_le_of_le_one_left hp.le hy
  have hc := (ha a).2.2 _ _ h₁ h₂ h₃
  dsimp only [R] at hc
  rw [mul_div_cancel_right₀ _ hp.ne',mul_div_cancel_right₀ _ hp.ne',
    ← sub_mul,length_formula] at hc
  rw [agrees hn h]
  exact hc

end
end HeatKernel.FirstFoot.Witness
