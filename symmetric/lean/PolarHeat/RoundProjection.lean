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
    {x y : UnitVec E} {a b : Pair E} {r ρ : ℝ}

variable {X : Type} [MetricSpace X] {p : Pair E → X}

def pairCost (r ρ : ℝ) (a b : Pair E) := arc r a.1 b.1 ^ 2 + arc ρ a.2 b.2 ^ 2

structure Projection (r ρ : ℝ) (p : Pair E → X) : Prop where
  pos : 0 < r
  right : 0 < ρ
  onto : Function.Surjective p
  formula : ∀ a b, dist (p a) (p b) ^ 2 = min (pairCost r ρ a b) (pairCost r ρ a (anti b))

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

lemma cost_eq (hr : 0 < r) (hρ : 0 < ρ) : pairCost r ρ a b = 0 ↔ b = a := by
  constructor
  · unfold pairCost
    intro hh
    exact Prod.ext (arc_zero hr (by nlinarith [sq_nonneg (arc ρ a.2 b.2)]))
      (arc_zero hρ (by nlinarith [sq_nonneg (arc r a.1 b.1)]))
  rintro rfl
  simp [pairCost,arc_self]

namespace Projection
variable (h : Projection r ρ p)
include h

lemma fiber (a b : Pair E) : p b = p a ↔ b = a ∨ b = anti a := by
  rw [eq_comm,← dist_eq_zero,← sq_eq_zero_iff,h.formula]
  have hn (c : Pair E) : 0 ≤ pairCost r ρ a c := by unfold pairCost; positivity
  have he : anti b = a ↔ b = anti a := ⟨fun e => by rw [← e,anti_anti],
    fun e => by rw [e,anti_anti]⟩
  rw [← he,← cost_eq h.pos h.right,← cost_eq h.pos h.right]
  rcases le_total (pairCost r ρ a b) (pairCost r ρ a (anti b)) with ht|ht
  · rw [min_eq_left ht]
    exact ⟨Or.inl,fun o => o.elim id (fun hv => le_antisymm (ht.trans hv.le) (hn _))⟩
  rw [min_eq_right ht]
  exact ⟨Or.inr,fun o => o.elim (fun hv => le_antisymm (ht.trans hv.le) (hn _)) id⟩

lemma identify (a : Pair E) : p (anti a) = p a := (h.fiber _ _).mpr (.inr rfl)
end Projection
end
end PolarHeat.Round
