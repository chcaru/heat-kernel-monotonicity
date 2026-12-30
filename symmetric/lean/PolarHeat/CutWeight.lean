/-
Pass to the logarithmic derivative in the base probability normalization.
-/
import PolarHeat.CutSheetRate
import PolarHeat.SpatialLogarithm
import PolarHeat.MixedSeparation

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Bridge

variable {ι τ : Type} [Fintype ι] {R : ι → Factor V} {weight : ℝ → ℝ}
    {L Q H : Submodule ℤ V} {G : V → ℝ → V → ℝ} {W : τ → V}
    {c x v w z : V}

open Deck
variable {K U : ℝ → V → ℝ} {ξ : V} {i j : ι} {B C : ℝ}

theorem cut_rescale (he : ∀ t, 0 < t → U t = fun y => C * K t y)
    (hc : 0 < C) (hs : ∀ t, 0 < t → ContDiff ℝ 2 (K t))
    (hp : ∀ t, 0 < t → 0 < K t x)
    (h : Tendsto (fun t => (2*t / U t x) * fderiv ℝ (U t) x v)
      (𝓝[>] (0:ℝ)) (𝓝 B)) :
    Tendsto (fun t => 2*t * fderiv ℝ (log ∘ K t) x v)
      (𝓝[>] (0:ℝ)) (𝓝 B) := by
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [he _ ht,Riemann.Spatial.log_gradient (hs _ ht).contDiffAt (hp _ ht),
    fderiv_const_mul ((hs _ ht).differentiable (by decide) _),
    _root_.smul_apply,smul_eq_mul]
  have hx := hp _ ht
  field_simp
end
end PolarHeat
