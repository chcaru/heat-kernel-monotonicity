/-
Pointed uniqueness of a smooth universal cover when any joined universal model is available.
-/
import PolarHeat.RiemannianOver
import PolarHeat.PointedUniversal

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {X : Type} [MetricSpace X]
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ChartedSpace E X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open Set Metric
variable [IsRiemannianManifold 𝓘(ℝ,E) X] {Y : Type} [MetricSpace Y]

namespace LocalCover

variable {B : Type} [MetricSpace B] {p : X → B} {q : Y → B}

variable [SimplyConnectedSpace X] [SimplyConnectedSpace Y]
    [LocallyPathConnectedSpace Y]

include E

theorem smooth_at (c : LocalCover p) (d : LocalCover q)
    (k : PolarHeat.Joined Y) (a : X) (b : Y) (hb : q b = p a) :
    ∃ e : X ≃ᵢ Y, e a = b ∧ ∀ x, q (e x) = p x := by
  letI : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace E X
  obtain ⟨f,⟨hf,he⟩,-⟩ := d.2.1.existsUnique_continuousMap_lifts ⟨p,c.2.1.continuous⟩ a b hb
  obtain ⟨g,⟨hg,hj⟩,-⟩ := c.2.1.existsUnique_continuousMap_lifts ⟨q,d.2.1.continuous⟩ b a hb.symm
  change q ∘ f = p at he
  change p ∘ g = q at hj
  have h₁ : g ∘ f = id := c.2.1.eq_of_comp_eq (g.continuous.comp f.continuous) continuous_id
    (by rw [← Function.comp_assoc,hj,he,Function.comp_id]) a (by simp [hf,hg])
  have h₂ : f ∘ g = id := d.2.1.eq_of_comp_eq (f.continuous.comp g.continuous) continuous_id
    (by rw [← Function.comp_assoc,he,hj,Function.comp_id]) b (by simp [hf,hg])
  let u : X ≃ₜ Y := ⟨⟨f,g,congrFun h₁,congrFun h₂⟩,f.continuous,g.continuous⟩
  exact ⟨⟨u.toEquiv,c.intrinsic_over E d k u he⟩,hf,congrFun he⟩

end LocalCover

end
end PolarHeat.Riemann
