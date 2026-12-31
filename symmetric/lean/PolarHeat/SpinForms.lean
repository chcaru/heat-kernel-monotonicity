/-
Every form of Spin(8) is positive. In the higher even ranks and in odd dimension the only positive quotient is SO, with its projection.
-/
import PolarHeat.MarkedRotations

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.RotationGroup
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance] euclidean
open NormedSpace MatrixFlow
variable {U V A B : Mat ι} {x y : SO ι} {u v : Alg ι}

open PDE ClassicalType
variable {n k : ℕ} {i j : Fin (n+1)}

open Riemann MeasureTheory
variable {X : Type} [MetricSpace X] [ChartedSpace (Alg (Row n k)) X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,Alg (Row n k)) x)]
    {a : X ≃ SO (Row n k)}

open Deck
variable {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
    {Y : Type} [MetricSpace Y] [ChartedSpace T Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,T) y)]
    {p : Y → X}

variable {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    {Z : Type} [MetricSpace Z] [ChartedSpace B Z]
    [RiemannianBundle (fun z : Z => TangentSpace 𝓘(ℝ,B) z)]
    {r : Y → Z}

set_option maxHeartbeats 600000 in
theorem Model.forms [Subsingleton (Fin k)] (m : Model a) (hn : 3 ≤ n)
    (u : Riemann.Symmetric T Y) [SimplyConnectedSpace Y] (c : LocalCover p)
    (v : Riemann.Symmetric B Z) (g : LocalCover r)
    [MeasurableSpace Z] [BorelSpace Z] {μ : Measure Z} {K : ℝ → Z → Z → ℝ}
    (h : HeatKernel B μ K) :
    Equivalent K ((n = 3 ∧ k = 0) ∨ Nonempty (X ≃ᵢ Z)) ∧
    (¬((n = 3 ∧ k = 0) ∨ Nonempty (X ≃ᵢ Z)) → {t | Good K t}.Finite ∧ FixedRise K) ∧
    (¬(n = 3 ∧ k = 0) → Strict K → ∃! e : X ≃ᵢ Z, ∀ y, e (p y) = r y) := by
  obtain ⟨q⟩ := m.spin hn u c
  obtain ⟨R⟩ := u.reflections
  obtain ⟨t⟩ := q.central_action u R
  obtain ⟨L,b,-⟩ := q.classify_cover u R t m.symmetric c
  obtain ⟨D,w,-⟩ := q.classify_cover u R t v g
  obtain ⟨j,-⟩ := b.flat
  obtain ⟨z,-⟩ := w.flat
  have hh := z.signed_classification v h (family k hn)
  have hp (he : ¬(n = 3 ∧ k = 0)) (hs : Strict K) : ∃! e : X ≃ᵢ Z, ∀ y, e (p y) = r y := by
    apply (q.equivalent_forms u R t m.symmetric v b w).mpr
    exact ((m.marked hn j).resolve_left he).trans
      (((listed_iff k hn D).mp ((hh.1.out 1 2).mp hs)).resolve_left he).symm
  have he : ClassicalType.Listed (steps n) (2*k) 0 D ↔
      (n = 3 ∧ k = 0) ∨ Nonempty (X ≃ᵢ Z) := by
    constructor
    · intro hl
      by_cases e : n = 3 ∧ k = 0
      · exact .inl e
      obtain ⟨f,-⟩ := hp e ((hh.1.out 2 1).mp hl)
      exact .inr ⟨f⟩
    rintro (h₁|hhf)
    · exact (listed_iff k hn D).mpr (.inl h₁)
    exact (hh.1.out 1 2).mp (m.positive_copy hn v hhf.some h)
  rw [he] at hh
  exact ⟨hh.1,hh.2,hp⟩

end
end PolarHeat.RotationGroup
