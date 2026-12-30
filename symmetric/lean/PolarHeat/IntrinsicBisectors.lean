/-
The highest-root and mark-one distance theorem for every irreducible symmetric manifold.
-/
import PolarHeat.FlatChambers
import PolarHeat.AlcoveBisectors
import PolarHeat.IntrinsicIrreducible

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open PDE
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    (q : Restricted E X Q Λ) (s : Symmetric E X)

variable {D : Submodule ℤ V}

open Harmonic Dynkin Harmonic.Alcove

/-- The explicit distance test in a connected restricted root system. -/
structure BisectorLaws (Λ : Submodule ℤ V) (a : V → X) {u : V} (f : Dynkin.Frame Q u)
    {θ : V} (h : Highest Q u θ) : Prop where
  marks : (∀ i, 0 < mark f h i) ∧ (∑ i, mark f h i • i.val) = θ
  dual : ∀ i j, ⟪omega f i,j.val⟫ = Set.indicator {i} (fun _ => (1:ℝ)) j
  wall : ∀ x, 1 < ⟪x,θ⟫ → ‖flip θ 1 x‖ < ‖x‖
  test : ∀ x, Dominant Q u x →
    (Segment (fun t : ℝ => a (t • x)) ↔ ⟪x,θ⟫ ≤ 1 ∧
      ∀ i, mark f h i = 1 → omega f i ∈ Λ → 2 * ⟪x,omega f i⟫ ≤ ‖omega f i‖ ^ 2)
  vertices : ∀ x, x ∈ coweights Q ∧ Closed Q u x ∧ x ≠ 0 ↔
    ∃ i, mark f h i = 1 ∧ x = omega f i
  extra : ∀ z ∈ Λ, z ∉ corootSpan Q →
    ∃! i, mark f h i = 1 ∧ omega f i ∈ Λ ∧ z-omega f i ∈ corootSpan Q ∧
      ∀ x, Closed Q u x → ∀ v, z-v ∈ corootSpan Q → ‖x-omega f i‖ ≤ ‖x-v‖

theorem FlatChambers.explicit {a : V → X} (b : FlatChambers Q Λ a) {u : V}
    (f : Dynkin.Frame Q u) {θ : V} (h : Highest Q u θ) : BisectorLaws Λ a f h := by
  classical
  refine ⟨⟨mark_pos f h,marked f h⟩,?_,fun _ hx => shortens (f.ne h.1.1) hx,
    fun x hd => (b.minimizes x).trans (bisectors f h b.central hd),
    fun x => vertices_iff f h,fun z hz hn => coset f h b.central hz hn⟩
  intro i j
  rw [omega_simple]
  simp [Set.indicator]

include s in
theorem Restricted.bisectors (hi : Irreducible X) :
    (∃ u, Dynkin.Frame Q u) ∧ ∀ u, ∀ f : Dynkin.Frame Q u, (∃! θ, Highest Q u θ) ∧
      ∀ θ, ∀ h : Highest Q u θ, BisectorLaws Λ (q.expo ∘ q.J.axis) f h := by
  have b := q.chambers s
  obtain ⟨u,hu⟩ := b.regular
  have d : Dynkin.System Q := ⟨hu.toArrangement,(q.irreducible_iff s).mp hi⟩
  exact ⟨d.frame,fun _ f => ⟨highest f,fun _ h => b.explicit f h⟩⟩

end
end PolarHeat.Riemann
