/-
Comparing two covers, one with a Riemannian path metric and one with geodesic segments. No compactness is required.
-/
import PolarHeat.ShortSmoothLift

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

variable {f : X → Y}
include E
variable {B : Type} [MetricSpace B] {p : X → B} {q : Y → B}

theorem intrinsic_over (c : LocalCover p) (d : LocalCover q)
    (j : PolarHeat.Joined Y) (e : X ≃ₜ Y) (h : q ∘ e = p) : Isometry e := by
  apply Isometry.of_dist_eq
  intro x y
  apply le_antisymm
  · suffices hf : Contracts e from hf.short E x y
    intro u
    obtain ⟨r,hr,hu⟩ := c.2.2 u
    obtain ⟨s,hs,hv⟩ := d.2.2 (e u)
    refine ⟨ball u r ∩ e ⁻¹' ball (e u) s,
      isOpen_ball.inter (isOpen_ball.preimage e.continuous),
      ⟨mem_ball_self hr,mem_ball_self hs⟩,?_⟩
    rintro a ⟨ha,he⟩ b ⟨hb,hb'⟩
    rw [← hv _ he _ hb',show q (e a) = p a from congrFun h _,
      show q (e b) = p b from congrFun h _,hu a ha b hb]
  have h' : p ∘ e.symm = q := by rw [← h,Function.comp_assoc,e.self_comp_symm,Function.comp_id]
  simpa using d.nonexpansive c j e.symm.continuous h' (e x) (e y)

end LocalCover

end
end PolarHeat.Riemann
