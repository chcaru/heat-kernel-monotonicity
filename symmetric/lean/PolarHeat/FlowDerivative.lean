/-
Exact cancellation of the inverse times in the differentiated local test.
-/
import PolarHeat.GaussianAdjoint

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


variable [CompactSpace X]

def flux (P : Patch V X) (t u : ℝ) :=
  (P.observe P.coords.yd t u / u + P.observe (P.coords.yd * P.B) t u)/2

omit [FiniteDimensional ℝ V] [CompactSpace X] in
lemma flux_eq (h : Stein P.E P.coords (P.slice t u) u P.dim) (hu : 0 < u) :
    P.J t u = P.flux t u := by
  rw [J,if_neg hu.ne',h.tangent,flux,observe,observe,
    Coordinates.adjust,Coordinates.weight,smul_mul_assoc,map_smul,smul_eq_mul,Coordinates.linear,
    show P.coords.B = P.B from rfl]
  ring

lemma Equation.i_rate (h : P.Equation S A R) (hu : 0 < u) (ht : u < t) :
    HasDerivAt (P.I t)
      (P.E.val (-A * (P.slice t u).mass - P.gaussian u * R (t-u))) u := by
  have he := h.test (constant_test P S) hu ht
  simp only [residual,smul_zero,sub_self,one_mul,zero_sub] at he
  apply he.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hu] with v hv
  rw [I,if_neg (ne_of_gt hv),observe,one_mul]

def bulk (P : Patch V X) (A F : C(X,ℝ)) :=
  (-1/2:ℝ) • (F + P.coords.yd * P.B * A)

def border (P : Patch V X) (u : ℝ) :=
  (1/2:ℝ) • ((1/u) • P.coords.yd + P.coords.yd * P.B)

lemma Equation.flux_rate (h : P.Equation S A R)
    (hf : P.Test S (P.coords.yd*P.B) (P.coords.yd*A) F)
    (hu : 0 < u) (ht : u < t) :
    HasDerivAt (P.flux t)
      (P.E.val (P.bulk A F * (P.slice t u).mass - P.border u * (P.gaussian u * R (t-u)))) u := by
  have h1 := h.test (coordinate_test h.tangent) hu ht
  have h2 := h.test hf hu ht
  have hd := (((h1.div (hasDerivAt_id' u) hu.ne').add h2).div_const 2)
  refine hd.congr_deriv ?_
  simp only [observe]
  let W := P.coords.yd
  have he : P.bulk A F * (P.slice t u).mass - P.border u * (P.gaussian u * R (t-u)) =
      (1/2:ℝ) • ((1/u^2) • (u • P.residual A R W W 0 t u - W * (P.slice t u).mass) +
        P.residual A R (W*P.B) (W*A) F t u) := by
    ext x
    simp only [bulk,border,W,residual,ContinuousMap.smul_apply,ContinuousMap.mul_apply,
      ContinuousMap.sub_apply,ContinuousMap.add_apply,ContinuousMap.zero_apply,smul_eq_mul]
    field_simp
    ring
  rw [he]
  simp only [W,map_smul,smul_eq_mul,map_add,map_sub]
  ring

end Patch
end
end PolarHeat.Face
