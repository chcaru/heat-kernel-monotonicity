/-
Differentiation with respect to a moving pole preserves the support in the fixed window.
-/
import PolarHeat.PoleCore

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {f u : X → ℝ} {p x : X} {z : E}
open Geometry

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
open Metric
variable {G : E → E → Form E} {F : E → E → X} {Z : E × E → E} {r d : ℝ}

namespace Moving
variable {χ : E → ℝ} {S : Set E} {a : E} {y : X} {t : ℝ} {n m : ℕ}

namespace Patch

variable (b : Patch x G F Z r d χ S)
variable [FiniteDimensional ℝ E]
variable [IsManifold 𝓘(ℝ,E) ∞ X] {v : E}
open Pole
include b

def variation (A : E → ℝ → X → ℝ) (a v : E) (t : ℝ) (y : X) :=
  fderiv ℝ (fun p => A p t y) a v

def remainder (Z : E × E → E) (x : X) (A : E → ℝ → X → ℝ) (a v : E) (t : ℝ) (y : X) :=
  variation A a v t y + speed Z a v (chartAt E x y) * A a t y / t

omit [IsManifold 𝓘(ℝ,E) ∞ X] in
theorem common_support (ha : a ∈ S) (hy : y ∉ F a '' tsupport χ) (n : ℕ) (t : ℝ) :
    ∀ᶠ p in 𝓝 a, trial G F r χ n p t y = 0 ∧ force G F r χ n p t y = 0 := by
  by_cases hi : y ∈ ball x d
  · have ho : Z (a,chartAt E x y) ∉ tsupport χ :=
      fun h => hy ⟨_,h,(b.log a ha y hi).2.1⟩
    have hh : Continuous (fun p => Z (p,chartAt E x y)) :=
      b.moving.log.continuous.comp (continuous_id.prodMk continuous_const)
    filter_upwards [b.domain.mem_nhds ha,hh.continuousAt.eventually
      (isClosed_tsupport χ |>.isOpen_compl.mem_nhds ho)] with p hp hz
    rw [trial,force,b.near hp hi,b.near hp hi]
    exact cutoff_off (notMem_tsupport_iff_eventuallyEq.mp hz)
  have hl : d/2 < dist y x := (half_lt_self b.moving.small).trans_le (not_lt.mp hi)
  filter_upwards [b.domain.mem_nhds ha] with p hp using b.far hp hl n t

omit [IsManifold 𝓘(ℝ,E) ∞ X] in
theorem first_support (ha : a ∈ S) (hy : y ∉ F a '' tsupport χ) (v : E) (n : ℕ) (t : ℝ) :
    remainder Z x (trial G F r χ n) a v t y = 0 ∧
    variation (force G F r χ n) a v t y = 0 := by
  have hh := b.common_support ha hy n t
  have hu : (fun p => trial G F r χ n p t y) =ᶠ[𝓝 a] fun _ => 0 := hh.mono fun _ h => h.1
  have hf : (fun p => force G F r χ n p t y) =ᶠ[𝓝 a] fun _ => 0 := hh.mono fun _ h => h.2
  simp [remainder,variation,hu.fderiv_eq,hf.fderiv_eq,hu.self_of_nhds]
end Patch
end Moving
end
end PolarHeat.Riemann
