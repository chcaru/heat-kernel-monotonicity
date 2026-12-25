/-
A Gaussian series for the two turns moving together, with bounds on its derivative.
-/
import FirstFoot.RadialJoint

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Radial

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {d : ℕ} {t : ℝ}

theorem reparam_bound {f : Curve} (hf : Tame f) (y : ℝ) :
    Tame (fun h => f ((1+h)*y)) := by
  intro R x
  obtain ⟨u,hu,hb⟩ := hf ((1+R)*|y|) x
  refine ⟨u,hu,fun j h hh => hb j _ ?_⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right
    ((abs_add_le _ _).trans (by rw [abs_one]; exact add_le_add le_rfl hh)) (abs_nonneg _)

def reparam (A : Series) (y : ℝ) : Series where
  f h := A.f ((1+h)*y)
  d h := y • A.d ((1+h)*y)
  bound := reparam_bound A.bound y
  bound_d := (reparam_bound A.bound_d y).scale y
  deriv j h := by
    have he := (A.deriv j ((1+h)*y)).comp h (((hasDerivAt_id' h).const_add 1).mul_const y)
    simpa only [Function.comp_def,one_mul,mul_one,Pi.smul_apply,smul_eq_mul,mul_comm] using he

theorem reparam_rep {f : ℕ → ℝ → ℝ → ℝ} (hf : Gaussian.Represents f) (y : ℝ) :
    Gaussian.Represents (fun σ h x => f σ ((1+h)*y) x) := by
  obtain ⟨A,hA⟩ := hf
  exact ⟨reparam A y,fun σ h x => hA σ ((1+h)*y) x⟩

theorem single_rep (w : Orders (d+1)) (r : ℕ) (ht : 0 < t) :
    Gaussian.Represents (fun σ h x => exp (-(h*x)) *
      sample w (join (pureColumn σ h t x r) (core d σ t x))) := by
  have hm (j : Fin (d+1)) := ((pure_rep r (w j) ht).scale ((-1:ℝ)^j.val)).mul
    (common_rep ht (w ∘ j.succAbove))
  have hh := Gaussian.Represents.sum univ _ hm
  convert hh using 1
  funext σ h x
  rw [split,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [core_matches]
  ring

def curve (d r k : ℕ) (y t : ℝ) (σ : ℕ) (h x : ℝ) :=
  exp (-((h+(1+h)*y)*x)) * pairDet d σ t x h ((1+h)*y) r k

theorem curve_rep (d r k : ℕ) (y : ℝ) (ht : 0 < t) :
    Gaussian.Represents (curve d r k y t) := by
  let w := consecutive (d+2)
  have hm (j : Fin (d+2)) := ((reparam_rep (pure_rep k (w j) ht) y).scale
    ((-1:ℝ)^j.val)).mul (single_rep (w ∘ j.succAbove) r ht)
  have hh := Gaussian.Represents.sum univ _ hm
  convert hh using 1
  funext σ h x
  rw [curve,pairDet,pairRows,split,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [show -((h+(1+h)*y)*x) = -((1+h)*y*x) + -(h*x) by ring,exp_add]
  unfold w
  ring

end Radial

end
end HeatKernel.FirstFoot
