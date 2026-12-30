/-
Strict comparison against every different incident image of q follows from uniqueness in the open cell.
-/
import PolarHeat.InwardStar

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Riemann Geometry
open scoped ContDiff

open Harmonic
variable [FiniteDimensional ℝ V] {G : ℝ → V → ℝ}
    {A T : V ≃ₗᵢ[ℝ] V} {u w z : V} {s : ℝ}

theorem inward_strict (h : StarFlow R G) (e : Line R q d) (hx : W R q x ≠ 0)
    (hA : A ∈ stabilizer R q) (hne : A q ≠ q) : ⟪q,x⟫ < ⟪A q,x⟫ := by
  obtain ⟨s,hv,hs⟩ := ((inward_star h e hx).and self_mem_nhdsWithin).exists
  have hp : 0 < s := hs
  obtain ⟨hc,hu⟩ := h.central.interior h.weyl hv
  have hh := incident_period h.central hA
  have hn : ‖q+s • x‖ < ‖A q + s • x‖ := by
    by_contra! hm
    have hw : Nearest (corootSpan R) (q+s • x) (q-A q) := by
      refine ⟨hh,fun y hy => ?_⟩
      rw [show q+s • x-(q-A q) = A q+s • x by abel]
      simpa using hm.trans (show ‖q+s • x‖ ≤ _ by simpa using hc.2 _ hy)
    exact hne (sub_eq_zero.mp (hu.unique hc hw).symm).symm
  have ho := (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hn
  rw [norm_add_sq_real,norm_add_sq_real,A.norm_map,real_inner_smul_right,
    real_inner_smul_right] at ho
  exact lt_of_mul_lt_mul_left (by linarith : s * ⟪q,x⟫ < s * ⟪A q,x⟫) hp.le

end
end PolarHeat.Stratum
