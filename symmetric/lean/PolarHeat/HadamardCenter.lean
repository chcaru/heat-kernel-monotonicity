/-
No Euclidean factor implies trivial centralizer of the transvection group on the nonpositively curved factor.
-/
import PolarHeat.CliffordSplitting

open Filter Set Metric Function
open scoped Topology

namespace PolarHeat.Riemann
noncomputable section

variable {A X : Type} [MetricSpace A] [MetricSpace X]
    {p : A → X} {S : A → A ≃ᵢ A}

namespace Hadamard
variable {D : ℝ} {f : A ≃ᵢ A} {x y z q : A} {t : ℝ}

/-- Splitting off a real line, allowing the other factor to be a point. -/
def HasLineFactor (A : Type) [MetricSpace A] : Prop :=
  ∃ (Y : Type) (_ : MetricSpace Y) (e : A ≃ ℝ × Y),
    ∀ x y, dist x y^2 = dist (e x).1 (e y).1 ^ 2 + dist (e x).2 (e y).2 ^ 2

lemma displacement (h : PointReflections S) (j : PolarHeat.Joined A)
    (u : ∀ e ∈ transvections S, ∀ x, e (f x) = f (e x)) (o x : A) :
    dist x (f x) = dist o (f o) := by
  obtain ⟨e,he,rfl⟩ := h.transitive j o x
  rw [← u _ he,e.dist_eq]

theorem trivial (h : PointReflections S) (c : Comparison A)
    (hL : ¬ HasLineFactor A) (u : ∀ e ∈ transvections S, ∀ x, e (f x) = f (e x)) :
    f = 1 := by
  ext x
  change f x = x
  by_contra ne
  have w : Shift f (dist x (f x)) :=
    ⟨dist_pos.mpr (Ne.symm ne),displacement h c.joined u x⟩
  obtain ⟨e,a,_⟩ := w.splitting c x
  exact hL ⟨_,inferInstance,e,a⟩

end Hadamard

end
end PolarHeat.Riemann
