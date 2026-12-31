/-
Recover a homogeneous function of degree two from its Hessian at the origin.
-/
import PolarHeat.RoundLinearHomogeneity

open MeasureTheory Metric Finset Filter Module
open scoped RealInnerProductSpace Topology ContDiff

namespace PolarHeat.Round.Harmonics
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {u v w : V}

open InnerProductSpace
open scoped Laplacian
variable (A : V →L[ℝ] V)

variable {g : V → ℝ} (hg : ∀ x, HarmonicAt g x)
    (h : ∀ (t : ℝ) y, g (t • y) = t^2 * g y)

include hg h

lemma linear_radial (x : V) (t : ℝ) : fderiv ℝ g (t • x) x = 2*t*g x := by
  have he := ray hg x t
  simp only [h] at he
  simpa only [id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] using
    he.unique (((hasDerivAt_id' t).pow 2).mul_const (g x))

theorem quadratic_radial (x : V) :
    fderiv ℝ (fderiv ℝ g) 0 x x = 2 * g x := by
  have hd := (((hg ((0:ℝ) • x)).1.fderiv_right (m := 1) (by decide)).differentiableAt
    (by decide)).hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_id' (0:ℝ)).smul_const x)
  have he := hd.clm_apply (hasDerivAt_const (0:ℝ) x)
  simp only [Function.comp_def,one_smul,zero_smul,map_zero,add_zero,linear_radial hg h] at he
  simpa using he.unique (((hasDerivAt_id' (0:ℝ)).const_mul 2).mul_const (g x))
end
end PolarHeat.Round.Harmonics
