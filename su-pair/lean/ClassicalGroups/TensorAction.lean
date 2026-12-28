/-
Linear actions and their induced actions on linear maps and covectors.
-/
import ClassicalGroups.DualCoordinates
import ClassicalGroups.SmoothAverage

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.ClassicalGroups.Matching
noncomputable section

open Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

structure Rep (G E : Type) [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  act : G → E →L[ℝ] E
  cont : Continuous act
  one : ∀ x, act 1 x = x
  mul : ∀ g h x, act (g*h) x = act g (act h x)

namespace Rep

variable (a : Rep G E) (b : Rep G V)

omit [IsTopologicalGroup G] in
@[simp] theorem inv (g : G) (x : E) : a.act g⁻¹ (a.act g x) = x := by
  rw [← a.mul,inv_mul_cancel,a.one]

omit [IsTopologicalGroup G] in
@[simp] theorem cancel (g : G) (x : E) : a.act g (a.act g⁻¹ x) = x := by
  rw [← a.mul,mul_inv_cancel,a.one]

def hom : Rep G (E →L[ℝ] V) where
  act g := transport (a.act g⁻¹) (b.act g)
  cont := transport_continuous (a.cont.comp continuous_inv) b.cont
  one L := by
    ext v
    change b.act 1 (L (a.act (1:G)⁻¹ v)) = L v
    rw [inv_one,a.one,b.one]
  mul g h L := by
    ext v
    change b.act (g*h) (L (a.act (g*h)⁻¹ v)) = b.act g (b.act h (L (a.act h⁻¹ (a.act g⁻¹ v))))
    rw [mul_inv_rev,b.mul,a.mul]

theorem hom_eval (g : G) (L : E →L[ℝ] V) (x : E) :
    (a.hom b).act g L x = b.act g (L (a.act g⁻¹ x)) := rfl

theorem hom_apply (g : G) (L : E →L[ℝ] V) (x : E) :
    (a.hom b).act g L (a.act g x) = b.act g (L x) := by
  rw [hom_eval,a.inv]

theorem ext_on {g : G} {L : E →L[ℝ] V} {L' : E →L[ℝ] V}
    (h : ∀ x, L' (a.act g x) = b.act g (L x)) : L' = (a.hom b).act g L := by
  ext x
  simpa [a.cancel,hom_eval] using h (a.act g⁻¹ x)

def scalar : Rep G ℝ where
  act _ := ContinuousLinearMap.id ℝ ℝ
  cont := continuous_const
  one _ := rfl
  mul _ _ _ := rfl

def dual : Rep G (Co E) := a.hom scalar

theorem dual_apply (g : G) (p : Co E) (x : E) :
    a.dual.act g p (a.act g x) = p x := a.hom_apply scalar _ _ _

end Rep
end
end HeatKernel.ClassicalGroups.Matching
