/-
Scale every tangent direction into the common isometric neighborhood.
-/
import PolarHeat.PlaneLinearMap

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H X : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {M : SymmetricPair T H} [MetricSpace X]

namespace Orbit

open Metric Set Riemann
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {q : M.Orbit X} {f : W → X} {u v : W} {r t : ℝ} {d : q.Normal}

namespace Plane
variable (p : Plane d f r)
include p

variable [FiniteDimensional ℝ T]

omit [FiniteDimensional ℝ T] in
theorem within_radius (v : W) : ∃ t > (0:ℝ), t • v ∈ ball 0 r := by
  have hc : Continuous (fun t : ℝ => t • v) := by fun_prop
  have hm := (hc.tendsto 0).eventually (isOpen_ball.mem_nhds
    (show (0:ℝ) • v ∈ ball 0 r by simpa using p.pos))
  obtain ⟨t,ht,he⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
    (hm.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨t,ht,he⟩

theorem linear : ∃ A : W →ₗᵢ[ℝ] T, ∀ v ∈ ball 0 r, A v = lift d f v := by
  choose t ht hv using p.within_radius
  let L := fun v => (t v)⁻¹ • lift d f (t v • v)
  have hs (u v : W) : ⟪L u,L v⟫ = ⟪u,v⟫ := by
    unfold L
    rw [real_inner_smul_left,inner_smul_right,p.inner_product (hv u) (hv v),
      real_inner_smul_left,inner_smul_right]
    field_simp [(ht u).ne',(ht v).ne']
  obtain ⟨A,he⟩ := linear_map L hs
  refine ⟨A,fun v h => ?_⟩
  rw [he]
  have hb : ⟪L v,lift d f v⟫ = ⟪v,v⟫ := by
    rw [show L v = _ from rfl,real_inner_smul_left,p.inner_product (hv v) h,
      real_inner_smul_left,inv_mul_cancel_left₀ (ht v).ne']
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜:=ℝ)).mp
  rw [inner_sub_left,inner_sub_right,inner_sub_right,hs,p.inner_product h h,
    real_inner_comm (L v),hb]
  ring

end Plane
end Orbit
end SymmetricPair
end
end PolarHeat
