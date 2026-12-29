/-
Differentiate the localized heat average before using any spatial equation.
-/
import PolarHeat.AverageDerivative

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Face
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {X : Type} [TopologicalSpace X]

variable {P : Patch V X} {t u r ε τ a b A L : ℝ}

namespace Patch


variable (P)

def dGaussian (u : ℝ) : C(X,ℝ) :=
  P.gaussian u * ((1/(4*u^2)) • P.coords.yy - (P.dim/(2*u)) • (1:C(X,ℝ)))

def rescaling := ∀ u : ℝ, 0 < u →
  HasDerivAt P.normalization (-(P.dim/(2*u))*P.normalization u) u

lemma gaussian_profile [CompactSpace X] (u) :
    P.gaussian u = P.normalization u • profile P.coords.yy u := by
  ext x
  rw [ContinuousMap.smul_apply,profile_eq]
  rfl

variable {P} [CompactSpace X]

lemma gaussian_deriv (h : P.rescaling) (hu : 0 < u) :
    HasDerivAt P.gaussian (P.dGaussian u) u := by
  have hp := (h u hu).smul (profile_deriv P.coords.yy hu)
  rw [show P.gaussian = fun u => P.normalization u • profile P.coords.yy u from
    funext P.gaussian_profile]
  refine hp.congr_deriv ?_
  rw [dGaussian,P.gaussian_profile]
  ext x
  simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.sub_apply,
    ContinuousMap.mul_apply,smul_eq_mul,ContinuousMap.one_apply]
  ring

def observe (P : Patch V X) (φ : C(X,ℝ)) (t u : ℝ) := P.E.val (φ * (P.slice t u).mass)

lemma differentiate {Y' : C(X,ℝ)} (h : P.rescaling) (hu : 0 < u)
    (hy : HasDerivAt P.Y Y' (t-u)) (φ : C(X,ℝ)) :
    HasDerivAt (P.observe φ t)
      (P.E.val (φ * (P.dGaussian u * P.Y (t-u) - P.gaussian u * Y'))) u := by
  have hd : HasDerivAt (fun v => P.Y (t-v)) (-Y') u := by
    simpa [Function.comp_def] using!
      hy.scomp u ((hasDerivAt_id' u).const_sub t)
  have ht := ((gaussian_deriv h hu).mul hd).const_mul φ
  rw [mul_neg,← sub_eq_add_neg] at ht
  exact P.E.deriv ht

end Patch
end
end PolarHeat.Face
