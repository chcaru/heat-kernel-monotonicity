/-
The adjoint Gaussian identity follows by testing the ordinary weak equation, including the correction from every incident wall.
-/
import PolarHeat.WeakEquation

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Face
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {X : Type} [TopologicalSpace X]

open PDE
open scoped ContDiff

variable {ι : Type} [Fintype ι] {S : ι → Factor V} {f g : V → ℝ} {v y d : V} {u c : ℝ}

variable [FiniteDimensional ℝ V] {P : Patch V X} {A φ U F : C(X,ℝ)}
    {R : ℝ → C(X,ℝ)} {t r : ℝ}

namespace Patch


def opProduct (P : Patch V X) (φ U F : C(X,ℝ)) (u : ℝ) :=
  P.dGaussian u * φ + P.gaussian u * F - (1/u) • (P.gaussian u * U)

lemma bell_product (hf : ContDiff ℝ ∞ f) (he : P.dim = exponent S)
    (hφ : ∀ x, φ x = f (P.y x))
    (hU : ∀ x, U x = D (P.y x) f (P.y x))
    (hF : ∀ x, FreePoint S (P.y x) → F x = coneOp S f (P.y x)) (x)
    (hx : FreePoint S (P.y x)) :
    P.opProduct φ U F u x = coneOp S (bell u (P.normalization u) * f) (P.y x) := by
  rw [cone_product _ _ (smooth_bell ..) hf (bell_D u _ · (P.y x)),bell_op hx]
  have hg : P.gaussian u x = bell u (P.normalization u) (P.y x) := rfl
  simp only [opProduct,dGaussian,ContinuousMap.sub_apply,ContinuousMap.add_apply,
    ContinuousMap.mul_apply,ContinuousMap.smul_apply,smul_eq_mul,hg,hφ,hU,hF x hx,
    he,coords,ContinuousMap.coe_mk,ContinuousMap.one_apply]
  ring

def residual (P : Patch V X) (A : C(X,ℝ)) (R : ℝ → C(X,ℝ))
    (φ U F : C(X,ℝ)) (t u : ℝ) :=
  ((1/u) • U - F - φ*A) * (P.slice t u).mass -
    φ * (P.gaussian u * R (t-u))

variable [CompactSpace X]

lemma Equation.test (h : P.Equation S A R) (hp : P.Test S φ U F)
    (hu : 0 < u) (ht : u < t) :
    HasDerivAt (P.observe φ t) (P.E.val (P.residual A R φ U F t u)) u := by
  obtain ⟨f,hf,hφ,hU,hF⟩ := hp
  obtain ⟨T,hT,he⟩ := h.weak (t-u) (sub_pos.mpr ht)
  have hv := he _ ((smooth_bell u (P.normalization u)).mul hf)
    (P.gaussian u * φ) (P.opProduct φ U F u) (fun x => by rw [ContinuousMap.mul_apply,hφ];rfl)
    (bell_product hf h.dimension hφ hU hF)
  refine (differentiate h.scaling hu hT φ).congr_deriv ?_
  rw [mul_sub,← mul_assoc φ (P.gaussian u),mul_comm φ (P.gaussian u),map_sub,hv,← map_sub]
  congr 1
  ext x
  simp only [residual,opProduct,slice,ContinuousMap.add_apply,ContinuousMap.sub_apply,
    ContinuousMap.smul_apply,ContinuousMap.mul_apply,smul_eq_mul]
  ring

end Patch
end
end PolarHeat.Face
