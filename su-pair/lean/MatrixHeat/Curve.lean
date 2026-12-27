/-
Restriction to complexified time lines and exponential curves.
In the real directions these are the curves of the frame operator.
-/
import MatrixHeat.Line
import MatrixHeat.Series
import FirstFoot.GeometricCriterion

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

open Turns Weyl
open Wronskians
open scoped Matrix.Norms.L2Operator
open Geometric
open Lattice (Fiber)
open scoped ContDiff

variable {n : ℕ} {u : Vec n} {t : ℝ}

theorem curve (hn : 0 < n) (h : ℤ) {a : ℂ → Space n} (ha : Differentiable ℂ a)
    {z : ℂ} (hz : 0 < (a z).1.re) :
    LocalSeries (fun m : Fiber n h => term hn m.val ∘ a) z := by
  obtain ⟨r,hr,w,hw,hb⟩ := neighborhood hn (a z) hz h
  obtain ⟨d,hd,hd'⟩ := Metric.continuousAt_iff.mp (ha z).continuousAt r hr
  exact ⟨fun m => ((term_smooth hn m.val).differentiable (by simp)).comp ha,
    d,hd,w,hw,fun i _ hy => hb i _ (hd' hy)⟩

def block (hn : 0 < n) (h : ℤ) (t : ℝ) (M : Mat n) := part hn h (t,M)

theorem block_smooth (hn : 0 < n) (h : ℤ) (ht : 0 < t) :
    ContDiff ℝ 2 (block hn h t) := by
  rw [contDiff_iff_contDiffAt]
  intro M
  have hs : ContDiffAt ℂ ∞ (block hn h t) M :=
    (part_smooth hn ((t:ℂ),M) ht h).comp M (contDiffAt_const.prodMk contDiffAt_id)
  simpa using contDiffAt_infty.mp (hs.restrict_scalars ℝ) 2

theorem weight_derivative (m : Fin n → ℤ) (t : ℝ) :
    HasDerivAt (fun r => weight r m) (-(casimir m:ℂ) * weight t m) t := by
  have he := (((hasDerivAt_id' t).neg.mul_const (casimir m)).exp.ofReal_comp).const_mul
    (dimension m)
  refine he.congr_deriv ?_
  simp only [weight,Pi.neg_apply,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_one]
  ring

theorem block_time (hn : 0 < n) (h : ℤ) (ht : 0 < t) (M : Mat n) :
    HasSum (fun m : Fiber n h => -(casimir m.val:ℂ) * weight t m.val * chi hn m.val M)
      (deriv (fun r => block hn h r M) t) ∧
    DifferentiableAt ℝ (fun r => block hn h r M) t := by
  let a : ℂ → Space n := fun z => (z,M)
  have ha : Differentiable ℂ a := differentiable_id.prodMk (differentiable_const _)
  have he := (curve hn h ha (z := (t:ℂ)) ht).real_deriv
  refine ⟨he.1.congr_fun ?_,he.2⟩
  intro m
  simp only [Function.comp_apply,a,term,damp_real]
  exact ((weight_derivative m.val t).mul_const (chi hn m.val M)).deriv.symm

theorem block_square (hn : 0 < n) (h : ℤ) (ht : 0 < t) (M X : Mat n) :
    HasSum (fun m : Fiber n h => weight t m.val * square (chi hn m.val) M X)
      (square (block hn h t) M X) := by
  let a : ℂ → Space n := fun z => ((t:ℂ), M * NormedSpace.exp (z • X))
  have ha : Differentiable ℂ a :=
    (differentiable_const _).prodMk ((differentiable_const _).mul
      (fun z => (hasDerivAt_exp_smul_const X z).differentiableAt))
  have he := (curve hn h ha (z := ((0:ℝ):ℂ)) ht).real_second
  simp only [Function.comp_apply,a,term,damp_real,Complex.coe_smul,iteratedDeriv_const_mul_field] at he
  simpa only [square,secondOn,block,part,trajectory,term,damp_real] using! he

end
end HeatKernel.FirstFoot.MatrixHeat
