/-
Identify the leading heat amplitude with the root product on every admissible ray.
-/
import PolarHeat.JacobiExcess
import PolarHeat.IntegratedExcess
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

open Real Geometry SymmetricPair PDE Module

variable {g : (TangentSpace 𝓘(ℝ,E) x) → Form (TangentSpace 𝓘(ℝ,E) x)} {U : Set (TangentSpace 𝓘(ℝ,E) x)} (w : Window E (R.Exp h x) g U)
include w

theorem regular_flat (a : F) (ha : (a : TangentSpace 𝓘(ℝ,E) x) ∈ U) :
    JacobiFrame.Regular ((R.pair h x).roots hf) a := by
  intro i hi
  obtain ⟨z,hz,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot i.2.2
  have hp := (w.normalized.positive a).pos z hn
  rw [w.pull ha,R.root_row h x z hf a i hz,hi,zero_pow (by decide : 2 ≠ 0),
    zero_smul,_root_.zero_apply] at hp
  exact lt_irrefl _ hp

theorem principal_flat (a : F)
    (ha : raySet (a : TangentSpace 𝓘(ℝ,E) x) ⊆ U) :
    principal g a = amp ((R.pair h x).roots hf) a := by
  refine w.normalized.amplitude a (fun t ht => R.regular_flat h x hf w _ ?_)
    (fun t ht => R.excess_formula h x hf w (t • a) ?_)
  · exact ha ⟨t,ht,rfl⟩
  exact ha ⟨t,ht,rfl⟩
end Reflections

end
end PolarHeat.Riemann
