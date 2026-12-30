/-
Extra flat symmetries commute with the restricted heat evolution and fix the pole kernel.
-/
import PolarHeat.InvariantIntertwining
import PolarHeat.DistanceTesting
import PolarHeat.ExtraDistance
import PolarHeat.PositiveKernel

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable {U W : ℝ → X → ℝ} {t r : ℝ} {f g : X → ℝ}

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V} {n : ι → ℕ}
    {σ : X → X ≃ᵢ X} {x : X} {φ : V → X} {T : V ≃ₗᵢ[ℝ] V}
    (b : PolarRestriction E σ x Q Λ φ)

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (k : HeatKernel E μ K) (s : Symmetric E X)
    (p : CentralForm Q Λ) (hn : Natural Q n) (d : Extra Q Λ n T)

variable [DiscreteTopology Λ] [IsZLattice ℝ Λ]
include b k s p hn d

omit [BorelSpace X] in
theorem PolarRestriction.extra_action (w : Weyl Q)
    (hf : Continuous f) (hg : Continuous g)
    (hi : PoleInvariant σ x f) (hj : PoleInvariant σ x g)
    (he : ∀ v, g (φ v) = f (φ (T v))) (ht : 0 ≤ t) (v : V) :
    action μ K g t (φ v) = action μ K f t (φ (T v)) := by
  haveI := s.compact
  haveI := s.manifold
  haveI := Harmonic.group.finite p
  letI : Fintype (Harmonic.group Q) := Fintype.ofFinite _
  obtain ⟨q,hq⟩ := (Dynkin.arrangement p w).orient
  obtain ⟨P⟩ := make_family p hq
  have hu : action μ K f 0 = f := by funext y; simp [action]
  have hv : action μ K g 0 = g := by funext y; simp [action]
  apply b.intertwine p hn d P hq (k.solves f hf) (k.solves g hg) _ _ _ _ _ ht v
  all_goals simp only [hu,hv]; assumption

theorem PolarRestriction.extra_kernel (w : Weyl Q)
    (hφ : ∀ v, dist x (φ v) = ‖proj Λ v‖)
    (ht : 0 < t) (v : V) : K t x (φ (T v)) = K t x (φ v) := by
  haveI := s.compact
  have he := (s.fundamental k).2.1 t ht
  rw [he x,he x]
  symm
  apply k.distance_test ht
  intro a ha
  let f := fun y => a (dist x y)
  have hf : Continuous f := ha.comp (continuous_const.dist continuous_id)
  have hi : PoleInvariant σ x f := by
    intro u hu y
    have hs : connectedIsotropy σ x ⊆
        {u | ∃ e ∈ transvections σ, e x = x ∧ u = e} := connectedComponentIn_subset _ _
    obtain ⟨e,_,hx,rfl⟩ := hs hu
    simpa only [f,hx] using congrArg a (e.dist_eq x y)
  exact b.extra_action k s p hn d w hf hf hi hi
    (fun z => by simp only [f,hφ,d.length]) ht.le v

end
end PolarHeat.Riemann
