/-
Linearity for both radial operators, stated using ordinary second
derivatives on the straight and exponential curves.
-/
import FirstFoot.GeometricCriterion
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

open Turns Weyl
open Wronskians
open scoped Matrix.Norms.L2Operator
open Torus Geometric
open scoped ContDiff

variable {n : ℕ} {u : Vec n} {t : ℝ}

theorem trajectory_smooth (M X : Mat n) : ContDiff ℝ 2 (trajectory M X) := by
  have hd : Differentiable ℝ (trajectory M X) := fun s =>
    (trajectory_deriv M X s).differentiableAt
  have hv : deriv (trajectory M X) = fun s => trajectory M X s * X :=
    funext fun s => (trajectory_deriv M X s).deriv
  have h1 : ContDiff ℝ 1 (trajectory M X) := contDiff_one_iff_deriv.mpr
    ⟨hd,hv.symm ▸ hd.continuous.mul continuous_const⟩
  rw [show (2:WithTop ℕ∞) = 1+1 by norm_num,contDiff_succ_iff_deriv,hv]
  exact ⟨hd,by simp,h1.mul contDiff_const⟩

theorem square_lin {G H : Mat n → ℂ} (hg : ContDiff ℝ 2 G) (hh : ContDiff ℝ 2 H)
    (c : ℂ) (M X : Mat n) :
    square (fun N => G N + c * H N) M X = square G M X + c * square H M X := by
  have h0 : ContDiff ℝ (↑(2:ℕ)) (fun s => G (trajectory M X s)) :=
    by simpa [Function.comp_def] using hg.comp (trajectory_smooth M X)
  have h1 : ContDiff ℝ (↑(2:ℕ)) (fun s => c * H (trajectory M X s)) :=
    by simpa using (contDiff_const (c := c)).mul (hh.comp (trajectory_smooth M X))
  rw [square,secondOn,iteratedDeriv_fun_add (h0.contDiffAt) (h1.contDiffAt),
    iteratedDeriv_const_mul_field]
  rfl

theorem laplace_lin (b : Fin n) {G H : Mat n → ℂ} (hg : ContDiff ℝ 2 G) (hh : ContDiff ℝ 2 H)
    (c : ℂ) (M : Mat n) :
    laplace b (fun N => G N + c * H N) M = laplace b G M + c * laplace b H M := by
  simp only [(canonical_frame b).laplace b (hg.add (contDiff_const.mul hh)),
    (canonical_frame b).laplace b hg,(canonical_frame b).laplace b hh,
    square_lin hg hh,sum_add_distrib,mul_sum]

theorem second_lin {f g : Vec n → ℂ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (c : ℂ) (v x : Vec n) :
    second v (fun y => f y + c * g y) x = second v f x + c * second v g x := by
  have ht : ContDiff ℝ 2 (fun s : ℝ => s • v + x) := by fun_prop
  have h0 : ContDiff ℝ (↑(2:ℕ)) (fun s : ℝ => f (s • v+x)) :=
    by simpa [Function.comp_def] using hf.comp ht
  have h1 : ContDiff ℝ (↑(2:ℕ)) (fun s : ℝ => c * g (s • v+x)) :=
    by simpa using (contDiff_const (c := c)).mul (hg.comp ht)
  rw [← along_second (hf.add (contDiff_const.mul hg)),← along_second hf,← along_second hg,
    iteratedDeriv_fun_add h0.contDiffAt h1.contDiffAt,iteratedDeriv_const_mul_field]

theorem radial_lin {f g : Vec n → ℂ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (c : ℂ) (x : Vec n) :
    radial (fun y => f y + c * g y) x = radial f x + c * radial g x := by
  simp only [radial,second_lin hf hg,sum_add_distrib,← mul_sum]
  ring

end
end HeatKernel.FirstFoot.MatrixHeat
