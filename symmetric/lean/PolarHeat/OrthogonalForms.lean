/-
Positive heat on an arbitrary isometric copy forces the listed period condition.
-/
import PolarHeat.SpinGroup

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

lemma Model.positive_copy [Subsingleton (Fin k)] (m : Model a) (hn : 3 ≤ n)
    (v : Riemann.Symmetric B Z) (e : X ≃ᵢ Z)
    [MeasurableSpace Z] [BorelSpace Z] {μ : Measure Z} {K : ℝ → Z → Z → ℝ}
    (d : HeatKernel B μ K) : Strict K := by
  haveI := m.compact
  have h : LocalCover (⇑e) :=
    ⟨e.surjective,isLocalHomeomorph_iff_isCoveringMap.mp e.toHomeomorph.isLocalHomeomorph,
      fun _ => ⟨1,one_pos,fun _ _ _ _ => e.dist_eq _ _⟩⟩
  obtain ⟨R⟩ := m.symmetric.reflections
  obtain ⟨t⟩ := m.chart.central_action m.symmetric R
  obtain ⟨L,b,-⟩ := m.chart.classify_cover m.symmetric R t v h
  obtain ⟨q,-⟩ := b.flat
  have g : L = cube (steps n) := by
    apply le_antisymm _ b.lower
    intro z hz
    let x := a.symm 1
    have he : e (t.move z x) = e x := (b.fibers _ _).mpr ⟨z,hz,rfl⟩
    exact (t.stabilizes (b.upper hz) _).mp (e.injective he)
  exact ((q.signed_classification v d (family k hn)).1.out 2 1).mp (Or.inr (Or.inr g))

end
end PolarHeat.RotationGroup
