/-
The group laws follow by uniqueness of lifts on connected products, with no globally chosen section.
-/
import PolarHeat.GroupOperationLift

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {X Y : Type} [MetricSpace X] [MetricSpace Y] [Group X]
    {p : Y → X}

variable {u : Y} (b : LiftOps p u) [PreconnectedSpace Y] (c : LocalCover p) (h : p u = 1)

namespace LiftOps
include b c

lemma assoc (a d e : Y) : b.m (b.m a d) e = b.m a (b.m d e) := by
  let f := fun z : (Y × Y) × Y => b.m (b.m z.1.1 z.1.2) z.2
  let g := fun z : (Y × Y) × Y => b.m z.1.1 (b.m z.1.2 z.2)
  have hf : Continuous f := b.cm.comp ((b.cm.comp continuous_fst).prodMk continuous_snd)
  have hg : Continuous g := b.cm.comp
    ((continuous_fst.comp continuous_fst).prodMk (b.cm.comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
  exact congrFun (c.2.1.eq_of_comp_eq hf hg (by ext z; simp [f,g,b.mul,mul_assoc])
    ((u,u),u) (by simp [f,g,b.unit])) ((a,d),e)

include h
lemma one_mul (a : Y) : b.m u a = a := by
  have hf : Continuous (b.m u) := b.cm.comp (continuous_const.prodMk continuous_id)
  exact congrFun (c.2.1.eq_of_comp_eq hf continuous_id (by ext z; simp [b.mul,h]) u b.unit) a

lemma mul_one (a : Y) : b.m a u = a := by
  have hf : Continuous (fun z => b.m z u) := b.cm.comp (continuous_id.prodMk continuous_const)
  exact congrFun (c.2.1.eq_of_comp_eq hf continuous_id (by ext z; simp [b.mul,h]) u b.unit) a

lemma cancel (a : Y) : b.m (b.i a) a = u := by
  have hf : Continuous (fun z => b.m (b.i z) z) := b.cm.comp (b.ci.prodMk continuous_id)
  exact congrFun (c.2.1.eq_of_comp_eq hf (continuous_const (y := u))
    (by ext z; simp [b.mul,h,b.inverse]) u (by rw [b.inv,b.unit])) a

end LiftOps

end
end PolarHeat.Riemann
