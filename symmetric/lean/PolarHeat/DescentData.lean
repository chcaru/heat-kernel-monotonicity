/-
Realize the descent hypotheses for every finite central quotient.
-/
import PolarHeat.CentralReversals
import PolarHeat.DescentSymmetry
import PolarHeat.LeafReflection
import PolarHeat.PolarCoordinates

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : X → H}

open Representation Representation.Full MatrixFlow

namespace Reflections

variable (R : Reflections E X) (h : Full E b)
    {x : X} {A B : H →L[ℝ] H}

variable [FiniteDimensional ℝ H] [CompactSpace X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable (x : X) (v : TangentSpace 𝓘(ℝ,E) x)

open PDE Harmonic.Alcove
variable [FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,E) x)]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} {Q : ι → Factor V} {Λ L : Submodule ℤ V} {a : V → X}
    {Y : Type} [MetricSpace Y] {p : X → Y}
    {τ : Type} [Finite τ] {w : τ → V}

set_option maxHeartbeats 600000 in
theorem descent (d : CentralAction Q Λ a R.s) (hi : L ≤ coweights Q)
    (tr : Transversal L Λ w) (c : LocalCover p) (hf : d.Fibers L p)
    (hd : ∀ x y, dist (p x) (p y) = d.gap L x y) :
    Nonempty ((R.orbit h x).Descent p) := by
  let M := R.pair h x
  let q := R.orbit h x
  obtain ⟨g⟩ := q.normal
  refine ⟨g,c,?_,d.metric_formula hi tr hf hd,?_⟩
  · intro u v he
    obtain ⟨z,hz,rfl⟩ := (hf u v).mp he.symm
    let e := d.isom (hi hz)
    have hm : h.rep e ∈ M.G := ⟨e,rfl⟩
    have hn : q.move (h.rep e) = e := h.move_rep _
    refine ⟨_,hm,?_,fun t => ?_⟩ <;> rw [hn]
    · rfl
    exact (hf _ _).mpr ⟨z,hz,rfl⟩
  intro u
  let e := q.move (M.travel u)
  let y := e q.o
  obtain ⟨s,h₀,h₁,hs⟩ := d.reverse hi tr hd c.1 y (R.point y).1 (R.point y).2.1
  refine ⟨s,h₀,h₁,fun v => ?_⟩
  have he : R.s x (q.exp v) = q.exp (-v) := by
    have ht := q.reverse_exp v
    change h.move (h.rep (R.s x)) _ = _ at ht
    rwa [h.move_rep] at ht
  have hu : R.s y (e (q.exp v)) = e (R.s x (q.exp v)) :=
    (R.metric.equivariant R.joined e x _).symm
  change s (p (e (q.exp v))) = p (e (q.exp (-v)))
  rw [hs,hu,he]

end Reflections

end
end PolarHeat.Riemann
