/-
Equality in the triangle inequality forces membership of the lifted radial segment.
-/
import PolarHeat.CellWindow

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

variable {F : Submodule ℝ (TangentSpace 𝓘(ℝ,E) x)}
    [FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,E) x)]
    (hf : (R.pair h x).Flat F) [Fintype ((R.pair h x).Root F)]

open Geometry

def Unbroken {T : Type} [Zero T] [SMul ℝ T] (φ : T → X) (a : T) : Prop :=
  ∀ y : X, dist (φ 0) y + dist (φ a) y = dist (φ 0) (φ a) → y ∈ φ '' raySet a

theorem unbroken (a : F) (ha : InCell ((R.pair h x).periods hf) a)
    (hs : Single ((R.pair h x).periods hf) a) :
    Unbroken (R.Exp h x) (a : TangentSpace 𝓘(ℝ,E) x) := by
  let g := R.metricRoots h x hf
  letI := g.discrete
  obtain ⟨r,hr,hh⟩ := hs.beyond ha
  let u : TangentSpace 𝓘(ℝ,E) x := a
  intro y hy
  by_cases hu : u = 0
  · change dist _ _ + dist (R.Exp h x u) _ = dist _ (R.Exp h x u) at hy
    rw [hu,dist_self] at hy
    exact ⟨0,ray_zero _,dist_eq_zero.mp (by linarith)⟩
  have hd := (g.M.cell g.T.mem).mp hh
  change dist x (R.Exp h x (r • u)) = ‖r • u‖ at hd
  obtain ⟨h₁,h₂,h₃⟩ := R.prolong h x u hr hd
  have hp := mul_pos (sub_pos.mpr hr) (norm_pos_iff.mpr hu)
  obtain ⟨t,ht,he⟩ := R.metric.inside R.joined ((R.minimizes h x u).mpr h₁)
    (z := R.Exp h x (r • u)) (p := y) (by simpa [h₂] using hp)
    (by simpa [R.Exp_zero] using h₃) (by simpa only [zero_smul,one_smul] using hy)
  exact ⟨t • u,⟨t,ht,rfl⟩,he⟩
end Reflections

end
end PolarHeat.Riemann
