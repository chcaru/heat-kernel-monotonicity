/-
A nonzero centralizer motion and the internal plane rotations fill the whole adjacent root space.
-/
import PolarHeat.RotationImage

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Module Submodule
variable {F : Submodule ℝ T} {a b c : F} {u z y : T}

namespace Centralizer
variable {M} (e : M.Centralizer F A) (h : M.Flat F)
    (hc : c ≠ 0) (gap : M.Missing (c+c)) (hd : ∀ x ∈ M.rootSpace b, M.ad A x = 0)
    (hv : v ∈ M.rootSpace b) (hx : u ∈ M.sweep a v) (hu : u ∈ M.rootSpace c) (hn : M.ad A u ≠ 0)
include e h hc gap hd hv hx hu hn

theorem orthogonal_mem (hz : z ∈ M.rootSpace c) (ho : ⟪z,u⟫ = 0) :
    z ∈ M.sweep a v := by
  have hy := e.preserves hu
  have hy' := e.stable (hd _ hv) hx
  have h0 : ⟪M.ad A u,u⟫ = 0 := by
    have he := M.ad_skew e.mem u u
    rw [real_inner_comm (M.ad A u) u] at he
    linarith
  have he : M.ad ⁅M.gen c (M.ad A u),M.gen c z⁆ u = 0 := by
    rw [M.plane_action hc hy hz gap h hu,ho,h0,zero_smul,zero_smul,sub_zero,smul_zero]
  have hs := e.second hd hv hx (M.central_pair hc hy hz gap) he
  rw [M.plane_action hc hy hz gap h hy,
    Submodule.smul_mem_iff _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc))] at hs
  have ht := (M.sweep a v).add_mem hs ((M.sweep a v).smul_mem ⟪z,M.ad A u⟫ hy')
  rwa [sub_add_cancel,Submodule.smul_mem_iff _ (inner_self_ne_zero.mpr hn)] at ht

theorem full : M.rootSpace c ≤ M.sweep a v := by
  intro z hz
  have hn' : u ≠ 0 := fun he => hn (by rw [he,map_zero])
  let t := ⟪z,u⟫ / ‖u‖^2
  have ht : ⟪z - t • u,u⟫ = 0 := by
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      show t * ‖u‖^2 = ⟪z,u⟫ from div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn')),sub_self]
  have hs := e.orthogonal_mem h hc gap hd hv hx hu hn ((M.rootSpace c).sub_mem hz
    ((M.rootSpace c).smul_mem t hu)) ht
  simpa only [sub_add_cancel] using (M.sweep a v).add_mem hs ((M.sweep a v).smul_mem t hx)

end Centralizer
end SymmetricPair
end
end PolarHeat
