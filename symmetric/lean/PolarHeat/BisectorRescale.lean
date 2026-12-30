/-
A common scalar normalization cancels from the normalized Hessian.
-/
import PolarHeat.BisectorFiniteTerm
import PolarHeat.SmoothLaplacian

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

namespace Bisector
variable {e d A B r m : ℝ} {f g a b : ℝ → ℝ}

variable {J : ℝ → V → ℝ}

theorem rescale {U : ℝ → V → ℝ} (hm : 0 < m)
    (he : ∀ t, 0 < t → U t = fun x => m * J t x)
    (hs : ∀ t, 0 < t → ContDiff ℝ 2 (J t))
    (hu : Tendsto (fun t => second (U t) (mid z) v z / U t (mid z) + B/t)
      (𝓝[>] (0:ℝ)) (𝓝 r)) :
    Tendsto (fun t => second (J t) (mid z) v z / J t (mid z) + B/t)
      (𝓝[>] (0:ℝ)) (𝓝 r) := by
  refine hu.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [show U t = m • J t from he t ht, Riemann.second_scalar (hs _ ht).contDiffAt,
    Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hm.ne']

end Bisector
end
end PolarHeat
