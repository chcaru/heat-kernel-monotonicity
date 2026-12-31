/-
Deck rigidity and exclusion of factors of noncompact type for any intrinsic symmetric universal product.
-/
import PolarHeat.ProductCoverAction
import PolarHeat.MetricReflections

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open PointReflections

theorem Symmetric.deck_actions (s : Symmetric E X)
    {ι : Type} [Fintype ι] {B : ι → Type} [∀ i, MetricSpace (B i)]
    {T : ∀ i, B i → B i ≃ᵢ B i} [SimplyConnectedSpace (PiLp 2 B)]
    {p : PiLp 2 B → X} (h : ∀ i, PointReflections (T i))
    (j : ∀ i, PolarHeat.Joined (B i)) (c : LocalCover p) :
    let U := PointReflections.product T
    IsConnected (PointReflections.transformations U) ∧
    IsDiscrete {g : PiLp 2 B → PiLp 2 B | Continuous g ∧ ∀ x, p (g x) = p x} ∧
    (∃ u : Symmetries X, ∀ a b, p (U a b) = u.flip (p a) (p b)) ∧
    (∀ i, ∀ x y : B i, ∃ e ∈ transvections U, (∀ z, z i = x → e z i = y) ∧
      ∀ k, k ≠ i → ∀ z, e z k = z k) ∧
    (∀ g : PiLp 2 B → PiLp 2 B, Continuous g → (∀ x, p (g x) = p x) →
      Isometry g ∧ Function.Surjective g ∧
      (∀ w ∈ transvections U, ∀ x, w (g x) = g (w x)) ∧
      ∀ i, ∃ u : B i ≃ᵢ B i, (∀ x, g x i = u (x i)) ∧
        ∀ w ∈ transvections (T i), ∀ z, w (u z) = u (w z)) ∧
    ∀ i, Hadamard.Comparison (B i) → Subsingleton (B i) ∨ Hadamard.HasLineFactor (B i) := by
  obtain ⟨v⟩ := s.reflections
  haveI := s.compact
  let o := Classical.arbitrary (PiLp 2 B)
  refine ⟨(assembled h).connected,c.discrete,⟨v.metric,descends h j v.metric v.joined c⟩,?_,
    fun _ => PointReflections.action h j v.metric v.joined c,nonpositive h j v.metric v.joined c⟩
  intro i x y
  obtain ⟨e,he,he'⟩ := (h i).transitive (j i) x y
  obtain ⟨g,hg,hi,hu⟩ := independent h o.ofLp i e he
  exact ⟨g,hg,fun z hz => by rw [hi,hz,he'],hu⟩
end
end PolarHeat.Riemann
