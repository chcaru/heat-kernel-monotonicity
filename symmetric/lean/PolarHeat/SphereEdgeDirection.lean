/-
The derivative along the edge is negative at its common foot and stays negative close to it.
-/
import PolarHeat.ResonantDerivative
import PolarHeat.FirstVariation

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Harmonic

open scoped ContDiff
namespace Spheres
variable {J : Fin (n+1) → ℕ}

variable (h : Chart r f) (hj : j ≠ 0) (hk : k ≠ 0) (he : j ≠ k)
include h hj hk he

variable {τ : Type} {D : Spectrum V τ}

variable [FiniteDimensional ℝ V]

theorem edge_gradient (p : Formula r s f D) (hs : 1 ≤ s) (hn : 2 ≤ n) :
    fderiv ℝ (D.layer (rate (minimum n r 0 s))) (point f j k) (direction f j k) =
      edgeSlope n s := by
  let v := direction f j k
  have h₀ : HasDerivAt (fun t : ℝ => f 0 + t • v) v (1/3) := by
    simpa using ((hasDerivAt_id' (1/3:ℝ)).smul_const v).const_add (f 0)
  have ht := (D.layer_smooth (rate (minimum n r 0 s))).differentiable (by simp)
  exact ((ht (point f j k)).hasFDerivAt.comp_hasDerivAt (1/3:ℝ)
    (l := D.layer (rate (minimum n r 0 s))) (f := fun t : ℝ => f 0 + t • v) h₀).unique
    (edge_derivative h hj hk he p hs hn)

theorem nearby (p : Formula r s f D) (hs : 1 ≤ s) (hn : 2 ≤ n) :
    ∀ᶠ u in 𝓝 (1/3:ℝ),
      fderiv ℝ (D.layer (rate (minimum n r 0 s))) (f 0 + u • direction f j k) (direction f j k) < 0 := by
  have hc := (D.layer_smooth (rate (minimum n r 0 s))).continuous_fderiv (by simp)
  have hd := (hc.comp (continuous_const.add (continuous_id.smul continuous_const)) :
    Continuous (fun t : ℝ => fderiv ℝ (D.layer (rate (minimum n r 0 s)))
      (f 0 + t • direction f j k)))
  exact ((hd.clm_apply (continuous_const (y := direction f j k))).tendsto _).eventually
    (gt_mem_nhds ((edge_gradient h hj hk he p hs hn).trans_lt (edgeSlope_neg (by linarith))))

end Spheres
end
end PolarHeat.ClassicalType
