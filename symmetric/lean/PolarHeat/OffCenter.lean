/-
Remove the derivative of the Euclidean Gaussian. The remaining gradient is regular near the moving center.
-/
import PolarHeat.TangentPatch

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

def offset (ε : ℝ) (x : X) := P.y x + ε • P.q

def errorGrad (r : ℝ) (x : X) :=
  P.grad r x + (P.Y r x/(2*r)) • (P.q+P.y x)

def correction (x : X) : ℝ := ⟪P.y x,P.d⟫ * P.B x / 2

def defect (t ε τ a b L : ℝ) (x : X) :=
  (1-ε)*⟪P.d,P.errorGrad (t-ε*t) x⟫ +
    (P.correction x - (L+τ*a) - b*⟪P.y x,P.d⟫)*P.Y (t-ε*t) x

lemma correction_eq (x) : P.coords.weight x = P.correction x := by
  simp [Coordinates.weight,coords,correction]
  ring

lemma error_radial (t ε : ℝ) (x) :
    P.coords.radialError (P.slice t (ε*t)) ε ((1-ε)*t) x =
      P.gaussian (ε*t) x * ⟪P.offset ε x,P.errorGrad (t-ε*t) x⟫ := by
  simp only [Coordinates.radialError,coords,slice,offset,errorGrad,ContinuousMap.add_apply,
    ContinuousMap.smul_apply,ContinuousMap.coe_mk,ContinuousMap.one_apply,
    ContinuousMap.mul_apply,smul_eq_mul,inner_add_left,real_inner_smul_left,
    inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    real_inner_comm (P.y x) P.q,sub_mul,one_mul]
  ring

lemma error_tangent (t ε τ a b L : ℝ) (x) :
    remainder P.coords (P.slice t (ε*t)) ε t τ a b L x =
      P.gaussian (ε*t) x * P.defect t ε τ a b L x := by
  simp only [remainder,Coordinates.diagonal,Coordinates.along,Coordinates.adjust,Coordinates.linear,
    ContinuousMap.add_apply,ContinuousMap.sub_apply,ContinuousMap.smul_apply,
    ContinuousMap.mul_apply,smul_eq_mul,P.correction_eq]
  simp only [coords,slice,defect,errorGrad,ContinuousMap.mul_apply,ContinuousMap.coe_mk,
    inner_add_right,real_inner_smul_right,real_inner_comm P.q P.d,real_inner_comm (P.y x) P.d,
    P.perp,sub_mul,one_mul]
  ring

end Patch
end
end PolarHeat.Face
