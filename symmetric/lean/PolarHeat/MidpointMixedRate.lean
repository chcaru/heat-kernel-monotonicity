/-
Retain the constant term after the leading inverse-time mixed Hessian of a single branch.
-/
import PolarHeat.MidpointLogJets

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open ClassicalType Geometry Module
open scoped ContDiff

variable {G F : ℝ → V → ℝ} {b : ℕ} {n m : ℝ}
    {f g : V → ℝ}

namespace InteriorAt
variable {z u v : V} (a : InteriorAt R (mid z) G)
    (hs : ∀ t : ℝ, 0 < t → ContDiff ℝ 2 (G t))
    (hp : ∀ t : ℝ, 0 < t → ∀ x, 0 < G t x)
    (hc : CentralValues R z)

include a hs hp hc

lemma first_limit (v : V) :
    Tendsto (fun t => fderiv ℝ (log ∘ G t) (mid z) v + ⟪v,z⟫/(4*t))
      (𝓝[>] (0:ℝ)) (𝓝 ⟪curvature R z,v⟫) := by
  have ht : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_right nhdsWithin_le_nhds
  have h := ((a.log_one hs hp hc v).mul ht).add_const ⟪curvature R z,v⟫
  rw [mul_zero,zero_add] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [id,div_mul_cancel₀ _ (ne_of_gt (show 0 < t from ht)),sub_add_cancel]

set_option maxHeartbeats 650000 in
theorem mixed_rate (hv : ⟪v,z⟫ = 0) :
    Tendsto (fun t => second (G t) (mid z) v z / G t (mid z) +
      ‖z‖^2/(4*t) * ⟪curvature R z,v⟫) (𝓝[>] (0:ℝ))
      (𝓝 (second (logAmp R) (mid z) v z + ⟪curvature R z,v⟫ * ⟪curvature R z,z⟫ -
        ‖z‖^2/4 * D v (correction R G) (mid z))) := by
  have he := ((a.log_two hp v z).add
    ((a.first_limit hs hp hc v).mul (a.first_limit hs hp hc z))).sub
      ((a.log_one hs hp hc v).const_mul (‖z‖^2/4))
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hd := (hs _ ht).contDiffAt (x := mid z)
  have ha := hp t ht (mid z)
  rw [Spatial.log_hessian hd ha,Spatial.log_gradient hd ha,Spatial.log_gradient hd ha,
    hv,real_inner_self_eq_norm_sq]
  ring

end InteriorAt
end
end PolarHeat.Riemann
