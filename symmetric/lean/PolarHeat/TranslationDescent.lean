/-
Bi-invariance passes to a quotient with the covering distance.
-/
import PolarHeat.GroupLawDescent

open Bundle Manifold Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {X Y : Type} [MetricSpace X] [MetricSpace Y] [Group X] [Group Y]
    {p : X →* Y} (c : Covering p)
include c

lemma descends_short (f : X → X) (g : Y → Y) (h : ∀ x, p (f x) = g (p x))
    (hi : Isometry f) (y z : Y) : dist (g y) (g z) ≤ dist y z := by
  obtain ⟨x,rfl⟩ := c.onto y
  obtain ⟨u,hu,he⟩ := c.lift x z
  rw [← hu,← h,← h]
  exact (c.short _ _).trans_eq ((hi.dist_eq _ _).trans (he.trans (by rw [hu])))

theorem descends_translations (l : ∀ x : X, Isometry (fun y => x * y))
    (r : ∀ x : X, Isometry (fun y => y * x)) :
    (∀ x : Y, Isometry (fun y => x * y)) ∧ ∀ x : Y, Isometry (fun y => y * x) := by
  have hl (x y z : Y) : dist (x*y) (x*z) ≤ dist y z := by
    obtain ⟨a,rfl⟩ := c.onto x
    exact descends_short c _ (fun u => p a * u) (map_mul p a) (l a) y z
  have hr (x y z : Y) : dist (y*x) (z*x) ≤ dist y z := by
    obtain ⟨a,rfl⟩ := c.onto x
    exact descends_short c _ (fun u => u * p a) (fun v => map_mul p v a) (r a) y z
  constructor
  · exact fun x => Isometry.of_dist_eq (fun y z =>
      le_antisymm (hl x y z) (by simpa using hl x⁻¹ (x*y) (x*z)))
  exact fun x => Isometry.of_dist_eq (fun y z =>
    le_antisymm (hr x y z) (by simpa using hr x⁻¹ (y*x) (z*x)))

end
end PolarHeat.Riemann
