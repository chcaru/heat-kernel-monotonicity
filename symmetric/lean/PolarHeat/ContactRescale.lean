/-
Cancel the common Gaussian scale in a logarithmic derivative.
-/
import PolarHeat.ContactValues
import PolarHeat.CutWeight

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Bridge

variable {ι τ : Type} [Fintype ι] {R : ι → Factor V} {σ : ℝ → ℝ}
    {L Q H : Submodule ℤ V} {G : V → ℝ → V → ℝ} {W : τ → V}
    {c x v w z : V}

variable {K U : ℝ → V → ℝ} {B C D : ℝ} {b : ℝ → ℝ}

lemma contact_rescale (he : ∀ t, 0 < t → U t = fun y => C * K t y)
    (hc : 0 < C) (hs : ∀ t, 0 < t → ContDiff ℝ 2 (K t))
    (hp : ∀ t, 0 < t → 0 < K t x) (hd : 0 < D)
    (h : Tendsto (fun t => (b t * σ t) * fderiv ℝ (U t) x v)
      (𝓝[>] (0:ℝ)) (𝓝 B))
    (hv : Tendsto (fun t => σ t * U t x) (𝓝[>] 0) (𝓝 D)) :
    Tendsto (fun t => b t * fderiv ℝ (log ∘ K t) x v)
      (𝓝[>] (0:ℝ)) (𝓝 (B/D)) := by
  refine (h.div hv hd.ne').congr' ?_
  filter_upwards [self_mem_nhdsWithin,hv.eventually_ne hd.ne'] with t ht ht'
  have hn : σ t ≠ 0 := left_ne_zero_of_mul ht'
  simp only [Pi.div_apply]
  rw [he _ ht,Riemann.Spatial.log_gradient (hs _ ht).contDiffAt (hp _ ht),
    fderiv_const_mul ((hs _ ht).differentiable (by decide) _),
    _root_.smul_apply,smul_eq_mul]
  have hx := hp _ ht
  field_simp
end
end PolarHeat
