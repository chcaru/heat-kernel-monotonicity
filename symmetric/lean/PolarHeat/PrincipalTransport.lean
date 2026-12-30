/-
Positive normalized solution of the first transport equation and the Euler step.
-/
import PolarHeat.TransportPrimitive
import PolarHeat.HeatPhase

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {g : E → Form E} {x : E} {z : E × E}

variable {G : Form E} {ι : Type} [Fintype ι] {a : ι → E}
    {f u v : E → ℝ}

open Real Module

variable {t : ℝ}

structure Normalized (g : E → Form E) : Prop where
  smooth : ContDiff ℝ ∞ g
  positive : ∀ x, Positive (g x)
  origin : g 0 = innerSL ℝ

def transport (g : E → Form E) (k : ℕ) (u : E → ℝ) (x : E) : ℝ :=
  fderiv ℝ u x x + ((k:ℝ) + excess g x) * u x

def principal (g : E → Form E) (x : E) : ℝ := exp (-radialPrimitive (excess g) x)

lemma principal_pos (g : E → Form E) (x : E) : 0 < principal g x := exp_pos _

@[simp] lemma principal_origin (g : E → Form E) : principal g 0 = 1 := by
  simp [principal,radialPrimitive]

namespace Normalized
variable (h : Normalized g)
include h

theorem principal_smooth : ContDiff ℝ ∞ (principal g) :=
  (radialPrimitive_smooth (excess_smooth h.smooth h.positive)).neg.exp

theorem principal_equation (x : E) : transport g 0 (principal g) x = 0 := by
  have hd := excess_smooth h.smooth h.positive
  have he := (radialPrimitive_smooth hd).differentiable (by simp) x
  unfold transport principal
  erw [first_exp he.neg,fderiv_neg,_root_.smul_apply,smul_eq_mul,
    _root_.neg_apply,radialPrimitive_equation hd,excess_zero h.origin]
  simp only [Pi.neg_apply]
  ring

theorem step (hf : ContDiff ℝ ∞ f) (k : ℕ) (x : E) :
    transport g (k+1) (fun y => principal g y * moment k f y) x =
      principal g x * f x := by
  have he := h.principal_equation x
  unfold transport at he ⊢
  rw [fixed_mul (h.principal_smooth.differentiable (by simp) x)
    ((moment_smooth hf k).differentiable (by simp) x)]
  have hs := moment_equation hf k x
  rw [smul_eq_mul] at hs
  push_cast at he ⊢
  linear_combination (moment k f x) * he + (principal g x) * hs

end Normalized
end
end PolarHeat.Geometry
