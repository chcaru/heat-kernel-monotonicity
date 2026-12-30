/-
Product rule for the rational radial operator on the flat.
-/
import PolarHeat.IncidentSlope
import PolarHeat.PulseTrace

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Geometry Riemann Module MeasureTheory
open scoped ContDiff
variable {a v : V} {s u : ℝ} {f : V → ℝ} {F H : ℝ × V → ℝ}

variable [FiniteDimensional ℝ V] {g : V → ℝ} {G : ℝ → V → ℝ}

def gradV (f : V → ℝ) (x : V) := (InnerProductSpace.toDual ℝ V).symm (fderiv ℝ f x)

lemma gradV_inner (f : V → ℝ) (x v : V) : ⟪gradV f x,v⟫ = fderiv ℝ f x v :=
  InnerProductSpace.toDual_symm_apply

lemma gradV_flip (f g : V → ℝ) (x : V) :
    fderiv ℝ f x (gradV g x) = fderiv ℝ g x (gradV f x) := by
  rw [← gradV_inner,← gradV_inner,real_inner_comm]

lemma gradV_sum (f g : V → ℝ) (x : V) :
    (∑ i, let e := stdOrthonormalBasis ℝ V i; fderiv ℝ f x e * fderiv ℝ g x e) =
      fderiv ℝ f x (gradV g x) := by
  have hh := congrArg (fderiv ℝ f x) ((stdOrthonormalBasis ℝ V).sum_repr' (gradV g x))
  simp only [map_sum,map_smul,smul_eq_mul] at hh
  rw [← hh]
  apply sum_congr rfl
  intro i _
  rw [real_inner_comm,gradV_inner,mul_comm]

lemma euclidean_mul (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    euclidean (fun y => f y * g y) x =
      f x * euclidean g x + g x * euclidean f x + 2 * fderiv ℝ f x (gradV g x) := by
  unfold euclidean
  simp only [second_product hf hg,sum_add_distrib,← mul_sum]
  rw [gradV_sum,gradV_sum,gradV_flip f g]
  ring

lemma rational_mul (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (R : ι → Factor V) (q : V) :
    rationalOp R q (fun y => f y * g y) x =
      f x * rationalOp R q g x + g x * rationalOp R q f x + 2 * fderiv ℝ f x (gradV g x) := by
  unfold rationalOp
  rw [euclidean_mul hf hg, mul_add,mul_add]
  have hc := hf.differentiableAt (by norm_num)
  have hd := hg.differentiableAt (by norm_num)
  simp only [fixed_mul hc hd,mul_add,add_div,sum_add_distrib,mul_sum]
  ring_nf
end
end PolarHeat.Stratum
