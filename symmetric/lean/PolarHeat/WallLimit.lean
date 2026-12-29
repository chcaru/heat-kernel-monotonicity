/-
The radial cotangent term at a singular hyperplane is forced by
the regular equation and reflection. This calculation is per factor,
so any finite number of walls may meet simultaneously.
-/
import PolarHeat.Drift

open Finset Real Filter
open scoped Topology

namespace PolarHeat.PDE
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace Factor

variable (r : Factor V) {u : Field V} {z : ℝ × V}

def Neumann (u : Field V) : Prop :=
  ∀ z, r.Singular z.2 → D (spatial r.a) u z = 0

lemma tangent_hessian (h : r.Neumann u) (hu : ContDiff ℝ ∞ u)
    (hz : r.Singular z.2) {v : V} (hv : ⟪r.a,v⟫ = 0) :
    D (spatial v) (D (spatial r.a) u) z = 0 := by
  have hd := at_zero (smoothD hu (spatial r.a)) z (spatial v)
  have he : (fun t : ℝ => D (spatial r.a) u (z + t • spatial v)) = fun _ => 0 := by
    funext t
    refine h _ ?_
    change sin (r.phase (z.2 + t • v)) = 0
    rw [r.phase_add, hv, mul_zero, mul_zero, add_zero]
    exact hz
  rw [he] at hd
  exact hd.unique (hasDerivAt_const 0 _)

lemma normal_hessian (h : r.Neumann u) (hu : ContDiff ℝ ∞ u)
    (hz : r.Singular z.2) {v : V} (hv : ⟪r.a,v⟫ ≠ 0) :
    D (spatial v) (D (spatial r.a) u) z =
      ⟪r.a,v⟫ / ‖r.a‖ ^ 2 * D (spatial r.a) (D (spatial r.a) u) z := by
  have ha : r.a ≠ 0 := fun he => hv (by rw [he, inner_zero_left])
  let b := ⟪r.a,v⟫ / ‖r.a‖ ^ 2
  have he : ⟪r.a,v - b • r.a⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr ha)), sub_self]
  have hd := r.tangent_hessian h hu hz he
  rw [show spatial (v - b • r.a) = spatial v - b • spatial r.a by ext <;> simp [spatial],
    D, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hd
  exact hd

lemma drift_limit (h : r.Neumann u) (hu : ContDiff ℝ ∞ u)
    (hz : r.Singular z.2) {v : V} (hv : ⟪r.a,v⟫ ≠ 0) :
    Tendsto (fun t : ℝ => r.m * π * cot (r.phase (z.2 + t • v)) *
      D (spatial r.a) u (z + t • spatial v)) (𝓝[≠] 0) (𝓝 (r.drift u z)) := by
  have ha : r.a ≠ 0 := fun he => hv (by rw [he, inner_zero_left])
  have hc : cos (r.phase z.2) ≠ 0 := by
    intro he
    have hi := sin_sq_add_cos_sq (r.phase z.2)
    rw [show sin (r.phase z.2) = 0 from hz, he] at hi
    norm_num at hi
  have hs : HasDerivAt (fun t : ℝ => r.phase (z.2 + t • v)) (π * ⟪r.a,v⟫) 0 := by
    simp only [r.phase_add]
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (π * ⟪r.a,v⟫)).const_add (r.phase z.2)
  have h1 := hs.sin.tendsto_slope_zero
  have h2 := (at_zero (smoothD hu (spatial r.a)) z (spatial v)).tendsto_slope_zero
  have h3 := (hs.cos.continuousAt.tendsto).mono_left
    (nhdsWithin_le_nhds (s := {0}ᶜ))
  simp only [zero_add, zero_smul, add_zero, show sin (r.phase z.2) = 0 from hz,
    h z hz, sub_zero, smul_eq_mul] at h1 h2 h3
  have hd := (h3.mul h2).div h1 (mul_ne_zero hc (mul_ne_zero pi_ne_zero hv))
  have he := hd.const_mul (r.m * π)
  rw [r.normal_hessian h hu hz hv] at he
  rw [drift, if_pos hz]
  convert! he using 2
  · rename_i t
    rw [cot_eq_cos_div_sin, Pi.div_apply]
    by_cases ht : t = 0
    · simp [ht, h z hz]
    field_simp
  field_simp

end Factor
end
end PolarHeat.PDE
