/-
Local data for derivative interpolation on arbitrary compact subsets of a chart.
-/
import PolarHeat.DerivativeSlack

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

open Real

namespace Stencil
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Y : Type}
    {U P Q : Set E} {D : Y → E → ℝ} {K : ℝ → Y → E → F}
    {t δ M : ℝ}

structure Growth (U : Set E) (K : ℝ → Y → E → F) : Prop where
  smooth : ∀ t : ℝ,0 < t → ∀ y, ContDiffOn ℝ ∞ (K t y) U
  polynomial : ∀ m : ℕ, ∀ P, IsCompact P → P ⊆ U →
    ∃ n : ℕ, ∃ C : ℝ,0 < C ∧ ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ y, ∀ p ∈ P,
      t^n * ‖iteratedFDeriv ℝ m (K t y) p‖ ≤ C

def Decay (U : Set E) (D : Y → E → ℝ) (K : ℝ → Y → E → F) : Prop :=
  ∀ P, IsCompact P → P ⊆ U → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ t in 𝓝[>] (0:ℝ),∀ y,∀ p ∈ P, ‖K t y p‖ ≤ exp ((ε-D y p)/(4*t))

def next (K : ℝ → Y → E → F) (t : ℝ) (y : Y) := fderiv ℝ (K t y)

theorem Growth.next (h : Growth U K) (ho : IsOpen U) :
    Growth U (Stencil.next K) := by
  constructor
  · intro t ht y
    exact (contDiffOn_succ_iff_fderiv_of_isOpen (n := ∞) ho).mp
      (by simpa using h.smooth _ ht y) |>.2.2
  intro m P hP hS
  obtain ⟨n,C,hC,hc⟩ := h.polynomial (m+1) P hP hS
  refine ⟨n,C,hC,fun t ht y p hp => ?_⟩
  rw [Stencil.next,norm_iteratedFDeriv_fderiv]
  exact hc t ht y p hp
end Stencil
end
end PolarHeat.Geometry
