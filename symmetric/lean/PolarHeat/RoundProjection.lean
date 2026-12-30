/-
The distance formula identifies exactly the two simultaneous antipodal representatives.
-/
import PolarHeat.RoundArc

open Filter Real Module Submodule
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Round
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {x y : UnitVec E} {a b : Pair E} {r : ℝ}

variable {X : Type} [MetricSpace X] {p : Pair E → X}

structure Projection (r : ℝ) (p : Pair E → X) : Prop where
  pos : 0 < r
  onto : Function.Surjective p
  formula : ∀ a b, dist (p a) (p b) ^ 2 = min (cost r a b) (cost r a (anti b))

omit [InnerProductSpace ℝ E] in
@[simp] lemma anti_anti (a : Pair E) : anti (anti a) = a := by
  simp [anti,opposite]

lemma arc_self (x : UnitVec E) : arc r x x = 0 := by
  simp [arc,x.property]

lemma arc_zero (hr : 0 < r) (h : arc r x y = 0) : y = x := by
  have he := (mul_eq_zero.mp h).resolve_left hr.ne'
  apply Subtype.ext
  rw [← sub_eq_zero,← norm_eq_zero,← sq_eq_zero_iff,norm_sub_sq_real,real_inner_comm,
    x.property,y.property]
  have hi := arccos_eq_zero.mp he
  nlinarith [sq_nonneg ‖x.val-y.val‖,norm_sub_sq_real x.val y.val,x.property,y.property]

lemma cost_eq (hr : 0 < r) : cost r a b = 0 ↔ b = a := by
  constructor
  · unfold cost
    intro hh
    exact Prod.ext (arc_zero hr (by nlinarith [sq_nonneg (arc r a.2 b.2)]))
      (arc_zero hr (by nlinarith [sq_nonneg (arc r a.1 b.1)]))
  rintro rfl
  simp [cost,arc_self]

namespace Projection
variable (h : Projection r p)
include h

lemma fiber (a b : Pair E) : p b = p a ↔ b = a ∨ b = anti a := by
  rw [eq_comm,← dist_eq_zero,← sq_eq_zero_iff,h.formula]
  have hn (c : Pair E) : 0 ≤ cost r a c := by unfold cost; positivity
  have he : anti b = a ↔ b = anti a := ⟨fun e => by rw [← e,anti_anti],
    fun e => by rw [e,anti_anti]⟩
  rw [← he,← cost_eq h.pos,← cost_eq h.pos]
  rcases le_total (cost r a b) (cost r a (anti b)) with ht|ht
  · rw [min_eq_left ht]
    exact ⟨Or.inl,fun o => o.elim id (fun hv => le_antisymm (ht.trans hv.le) (hn _))⟩
  rw [min_eq_right ht]
  exact ⟨Or.inr,fun o => o.elim (fun hv => le_antisymm (ht.trans hv.le) (hn _)) id⟩

lemma identify (a : Pair E) : p (anti a) = p a := (h.fiber _ _).mpr (.inr rfl)
end Projection
end
end PolarHeat.Round
