/-
Compute local inverse coordinates without choosing a sign for the input pair.
-/
import PolarHeat.RoundParametrization

open Filter Real Module Submodule
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Round
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {x y : UnitVec E} {a b : Pair E} {r ρ : ℝ}

variable {X : Type} [MetricSpace X] {p : Pair E → X}

namespace Frames
variable (s : Frames E F)

variable [FiniteDimensional ℝ E] (h : Projection r ρ p)

def patch (a : Pair E) : OpenPartialHomeomorph X (Two F) :=
  (Topology.IsOpenEmbedding.toOpenPartialHomeomorph _ (s.pair_embedding h a)).symm

lemma patch_inv (a : Pair E) : ⇑(s.patch h a).symm = p ∘ s.pair r ρ a := rfl

lemma patch_target (a : Pair E) : (s.patch h a).target = Set.univ := rfl

lemma patch_left (a : Pair E) (z : Two F) : s.patch h a (p (s.pair r ρ a z)) = z :=
  (s.patch h a).right_inv (show z ∈ (s.patch h a).target by rw [s.patch_target]; trivial)

lemma patch_center (a : Pair E) : p a ∈ (s.patch h a).source ∧ s.patch h a (p a) = 0 := by
  have hu := (s.patch h a).map_target (show (0 : Two F) ∈ (s.patch h a).target by
    rw [s.patch_target]; trivial)
  rw [s.patch_inv,Function.comp_apply,s.pair_zero] at hu
  exact ⟨hu,by simpa [s.pair_zero] using s.patch_left h a 0⟩

lemma patch_formula (hb : p b ∈ (s.patch h a).source) :
    s.patch h a (p b) = s.recover r ρ a b ∧
    ⟪a.1.val,b.1.val⟫ ≠ 0 ∧ ⟪a.2.val,b.2.val⟫ ≠ 0 := by
  let z := s.patch h a (p b)
  have he : p (s.pair r ρ a z) = p b := (s.patch h a).left_inv hb
  have h₁ : 0 < ⟪a.1.val,(s.pair r ρ a z).1.val⟫ := s.graph_pos _ _
  have h₂ : 0 < ⟪a.2.val,(s.pair r ρ a z).2.val⟫ := s.graph_pos _ _
  have hz := s.recover_pair h.pos h.right a z
  rcases (h.fiber _ _).mp he with hh|hh
  · rw [hh] at h₁ h₂ hz
    exact ⟨hz.symm,h₁.ne',h₂.ne'⟩
  rw [hh,s.recover_anti] at hz
  rw [hh] at h₁ h₂
  simp only [anti,opposite,inner_neg_right,neg_pos] at h₁ h₂
  exact ⟨hz.symm,h₁.ne,h₂.ne⟩
end Frames
end
end PolarHeat.Round
