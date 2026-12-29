/-
Smooth square-root regularizations preserve the unit gradient estimate.
-/
import PolarHeat.NormalCost
import Mathlib.Analysis.SpecialFunctions.Sqrt

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {g : E → Form E} {x : E} {z : E × E}


/-- A two-point function with a gradient bound in the second variable. -/
structure Test (g : E → Form E) (A : E × E → ℝ) (p : E × E) : Prop where
  smooth : ContDiffAt ℝ ∞ A p
  nonneg : 0 ≤ A p
  slope : ∀ v : E, (fderiv ℝ A p (0,v))^2 ≤ 2 * A p * g p.2 v v

lemma Normal.test {U : E × E → C(I,E × E)} {L : E × E → E × E} (H : Normal g x U L) :
    ∀ᶠ p in 𝓝 (x,x), Test g (cost g L) p := by
  filter_upwards [H.cost_smooth,H.eikonal_bound] with p hs he
  exact ⟨hs,he.1,he.2⟩

variable {A : E × E → ℝ} {a b : E} {ε : ℝ}

def radius (A : E × E → ℝ) (a : E) (ε : ℝ) (y : E) :=
  Real.sqrt (2 * A (a,y) + ε)

omit [FiniteDimensional ℝ E]

lemma Test.regular (h : Test g A (a,b)) (he : 0 < ε) :
    ContDiffAt ℝ ∞ (radius A a ε) b := by
  have ht := h.smooth.comp b (contDiffAt_const (c := a) |>.prodMk contDiffAt_id)
  have hp := h.nonneg
  exact ((contDiffAt_const.mul ht).add contDiffAt_const).sqrt
    (show 2 * A (a,b) + ε ≠ 0 by positivity)

lemma Test.derivative (h : Test g A (a,b)) (he : 0 < ε)
    (hg' : Positive (g b)) {α : ℝ → E} {t : ℝ} (ha : DifferentiableAt ℝ α t) (hb : b = α t) :
    (deriv (radius A a ε ∘ α) t)^2 ≤ g b (deriv α t) (deriv α t) := by
  subst b
  have hd := ((h.smooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t a).prodMk ha.hasDerivAt))
  have hp := h.nonneg
  have hn : 0 < 2 * A (a,α t) + ε := by positivity
  have hh := (((hd.const_mul 2).add_const ε).sqrt hn.ne').deriv
  change deriv (radius A a ε ∘ α) t =
    2 * fderiv ℝ A (a,α t) (0,deriv α t) / (2 * Real.sqrt (2 * A (a,α t) + ε)) at hh
  rw [hh,div_pow,mul_pow,mul_pow,Real.sq_sqrt hn.le,div_le_iff₀ (by positivity)]
  have hs := h.slope (deriv α t)
  have hg := hg'.nonneg (deriv α t)
  nlinarith [mul_nonneg he.le hg]

end
end PolarHeat.Geometry
