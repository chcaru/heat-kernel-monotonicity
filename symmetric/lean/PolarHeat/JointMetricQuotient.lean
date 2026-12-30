/-
Form the metric quotient and obtain a surjective projection with the two-lift distance formula.
-/
import PolarHeat.ArcJointDistance

open Filter Real Module Submodule
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Round
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {x y : UnitVec E} {a b : Pair E} {r ρ : ℝ}

variable {X : Type} [MetricSpace X] {p : Pair E → X}

namespace JointMetric

variable {c : Pair E}

lemma separate (A : Type) [PseudoMetricSpace A] :
    ∃ (Y : Type) (_ : MetricSpace Y) (p : A → Y), Function.Surjective p ∧
      ∀ a b, dist (p a) (p b) = dist a b :=
  ⟨SeparationQuotient A,inferInstance,SeparationQuotient.mk,
    SeparationQuotient.surjective_mk,SeparationQuotient.dist_mk⟩

theorem realize (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hr : 0 < r) (hρ : 0 < ρ)
    (ht : ∀ a b c : Pair E, path r ρ a c ≤ path r ρ a b + path r ρ b c) :
    ∃ (Y : Type) (_ : MetricSpace Y) (p : Pair E → Y), Projection r ρ p := by
  letI : PseudoMetricSpace (Pair E) := {
    dist := gap r ρ
    dist_self := gap_self
    dist_comm := gap_symm
    dist_triangle := gap_triangle ht }
  obtain ⟨Y,m,p,hp,h⟩ := separate (Pair E)
  exact ⟨Y,m,p,hr,hρ,hp,fun a b => by rw [h]; exact gap_sq⟩

end JointMetric
end
end PolarHeat.Round
