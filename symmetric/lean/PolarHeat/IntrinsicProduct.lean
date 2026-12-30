/-
Infinitely many distinct good times force an intrinsic Riemannian product with the induced roots and periods.
-/
import PolarHeat.SectorCoordinates
import PolarHeat.LeafRestricted
import PolarHeat.LeafSymmetric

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

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (k : HeatKernel E μ K)
include s k

open Deck

/-- The factor is a genuine symmetric manifold, with the specified
restricted roots and periods computed from a Riemannian exponential. -/
def Realizes (Y : Type) [MetricSpace Y] (Q : ι → Factor V) (Λ : Submodule ℤ V) : Prop :=
  ∃ (B : Type) (_ : NormedAddCommGroup B) (_ : InnerProductSpace ℝ B)
    (_ : FiniteDimensional ℝ B) (_ : ChartedSpace B Y)
    (_ : RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,B) y)),
    Symmetric B Y ∧ Nonempty (Restricted B Y Q Λ)

def Restricted.Decomposes (q : Restricted E X Q Λ) : Prop :=
  q.Split ∧ ∀ i : Piece Q Λ, Realizes (q.slice i.val) (rootsIn Q i.val) (periodsIn Λ i.val)

omit k [MeasurableSpace X] [BorelSpace X] in
theorem Symmetric.factors_at (x : X) :
    ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℝ W)
      (_ : FiniteDimensional ℝ W) (J : Type) (_ : Fintype J)
      (P : J → Factor W) (L : Submodule ℤ W) (r : Restricted E X P L),
      r.expo 0 = x ∧ (Decomposition P L → r.Decomposes) := by
  haveI := s.compact
  haveI := s.manifold
  haveI := s.distance
  haveI := s.tensor
  obtain ⟨H,h₁,h₂,h₃,b,h⟩ := s.model
  obtain ⟨A⟩ := s.reflections
  haveI : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,E) x) :=
    (inferInstance : FiniteDimensional ℝ E)
  let M := A.pair h x
  obtain ⟨F,-,hf⟩ := M.flat_through 0
  haveI := M.root_finite hf
  letI : Fintype (M.Root F) := Fintype.ofFinite _
  let D := A.restricted h x hf
  refine ⟨F,inferInstance,inferInstance,inferInstance,M.Root F,inferInstance,M.roots hf,
    M.periods hf,D,A.Exp_zero h x,fun d => ⟨⟨d,?_⟩,?_⟩⟩
  · let B := A.orbit h x
    have he : (fun i : Piece (M.roots hf) (M.periods hf) => D.slice i.val) =
        (fun i => B.piece (M.side i.val)) := by
      funext i
      exact congrArg B.piece (M.frame_sector hf (M.partition hf d i))
    change Nonempty (MetricProduct X (fun i => ↥((fun i : Piece (M.roots hf) (M.periods hf) =>
      D.slice i.val) i)))
    rw [he]
    exact ⟨M.metric_product hf d B⟩
  · intro i
    let B := A.orbit h x
    have p := M.partition hf d i
    have he : D.slice i.val = B.piece (M.side i.val) :=
      congrArg B.piece (M.frame_sector hf p)
    rw [he]
    obtain ⟨e⟩ := B.normal
    let a : B.Leaf (M.side i.val) := ⟨M.side_summand hf p,
      fun _ hv _ hw => B.radial_split hf p (d.projected i) hv hw,e⟩
    letI := a.atlas
    letI := a.manifold
    letI := a.speeds.tensor
    exact ⟨M.side i.val,inferInstance,inferInstance,inferInstance,a.atlas,
      a.speeds.tensor,a.realized,⟨a.restricted hf p⟩⟩

theorem Symmetric.decompose (x : X) (hi : InfinitelyOften K) :
    ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℝ W)
      (_ : FiniteDimensional ℝ W) (J : Type) (_ : Fintype J)
      (P : J → Factor W) (L : Submodule ℤ W) (r : Restricted E X P L),
      r.expo 0 = x ∧ r.Decomposes := by
  obtain ⟨W,_,_,_,J,_,P,L,r,hx,h⟩ := s.factors_at x
  exact ⟨W,inferInstance,inferInstance,inferInstance,J,inferInstance,P,L,r,hx,
    h (r.sectors s k hi)⟩

end
end PolarHeat.Riemann
