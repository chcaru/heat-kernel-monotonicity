/-
Pointed uniqueness of intrinsic universal covers without compactness, including transitivity on every fiber.
-/
import PolarHeat.CoverIsometries
import Mathlib.Topology.Homotopy.Lifting

open Filter Set Metric Function
open scoped Topology

namespace PolarHeat.Riemann
noncomputable section

variable {A X : Type} [MetricSpace A] [MetricSpace X]
    {p : A → X} {S : A → A ≃ᵢ A}

namespace LocalCover

variable {B : Type} [MetricSpace B] {q : B → X}
    [SimplyConnectedSpace A] [SimplyConnectedSpace B]
    [LocallyPathConnectedSpace A] [LocallyPathConnectedSpace B]

theorem same_at (c : LocalCover p) (d : LocalCover q) (j : PolarHeat.Joined A)
    (k : PolarHeat.Joined B) (a : A) (b : B) (hb : q b = p a) :
    ∃ e : A ≃ᵢ B, e a = b ∧ ∀ x, q (e x) = p x := by
  obtain ⟨f,⟨hf,he⟩,-⟩ := d.2.1.existsUnique_continuousMap_lifts ⟨p,c.2.1.continuous⟩ a b hb
  obtain ⟨g,⟨hg,hj⟩,-⟩ := c.2.1.existsUnique_continuousMap_lifts ⟨q,d.2.1.continuous⟩ b a hb.symm
  change q ∘ f = p at he
  change p ∘ g = q at hj
  have h₁ : g ∘ f = id := c.2.1.eq_of_comp_eq (g.continuous.comp f.continuous) continuous_id
    (by rw [← Function.comp_assoc,hj,he,Function.comp_id]) a (by simp [hf,hg])
  have h₂ : f ∘ g = id := d.2.1.eq_of_comp_eq (f.continuous.comp g.continuous) continuous_id
    (by rw [← Function.comp_assoc,he,hj,Function.comp_id]) b (by simp [hf,hg])
  let u : A ≃ₜ B := ⟨⟨f,g,congrFun h₁,congrFun h₂⟩,f.continuous,g.continuous⟩
  exact ⟨⟨u.toEquiv,c.over d j k u he⟩,hf,congrFun he⟩

theorem homogeneous (c : LocalCover p) (j : PolarHeat.Joined A)
    (a b : A) (hb : p b = p a) :
    ∃ e : A ≃ᵢ A, e a = b ∧ ∀ x, p (e x) = p x :=
  c.same_at c j j a b hb

end LocalCover
end
end PolarHeat.Riemann
