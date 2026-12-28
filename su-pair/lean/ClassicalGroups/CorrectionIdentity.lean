/-
The scalar Taylor identity for a solution of the operator equation.
-/
import ClassicalGroups.CorrectionFields

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.ClassicalGroups.Matching
noncomputable section

open Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
namespace Scene

variable (S : Scene G E V) {f : E → ℝ}
namespace Fields

variable {S} (D : S.Fields) [FiniteDimensional ℝ V]

def step (t : ℝ) (x : E) (Y : Co V →L[ℝ] V) := t • (D.M x + Y) (D.q x)

theorem scalar_eq (t : ℝ) (x : E) (Y : Co V →L[ℝ] V) (he : Y = t • D.rhs (t,x,Y)) :
    let u := D.step t x Y
    D.q x u + t * D.B x (D.q x) u + D.R (t,x,u) u u = t * D.q x (D.M x (D.q x)) := by
  let A := D.M x + Y
  let q := D.q x
  let R := D.R (t,x,D.step t x Y)
  have h : Y = t • (-cross A (D.B x + R.comp A)) := he
  have hh : q (Y q) = -(t * (D.B x q (A q) + R (A q) (A q))) := by
    rw [h,_root_.smul_apply,_root_.neg_apply,map_smul,map_neg,smul_eq_mul,cross_eval,
      _root_.add_apply,_root_.add_apply,ContinuousLinearMap.comp_apply,mul_neg]
  have hA : q (A q) = q (D.M x q) + q (Y q) := by unfold A; rw [_root_.add_apply,map_add]
  change q (t • A q) + t * D.B x q (t • A q) + R (t • A q) (t • A q) =
    t * q (D.M x q)
  simp only [map_smul,smul_eq_mul,_root_.smul_apply,hA,hh]
  ring

end Fields

end Scene
end
end HeatKernel.ClassicalGroups.Matching
