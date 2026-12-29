/-
Short-time necessity in all dimensions. This implication uses
only the Gaussian formula. No Fourier identity, full-rank assumption
or ambient lattice classification is needed.
-/
import PolarHeat.FlatGeometry
import PolarHeat.GaussianTrace

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable {L S T : Submodule ℤ V} [DiscreteTopology L] {q v : V}

lemma transverse_derivative (h : Split L S T) [DiscreteTopology S]
    (hq : Orth q T) (hv : Orth v T) {s : ℝ} (hs : 0 < s)
    (he : dtheta L s q = 0) : dtheta S s q v = 0 := by
  haveI : DiscreteTopology T := discrete_subperiod h.symm.le
  have hd : HasDerivAt (fun u : ℝ => q + u • v) v 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add q)
  have hL := (theta_deriv L hs q).comp_hasDerivAt_of_eq 0 hd (by simp)
  have hS := ((theta_deriv S hs q).comp_hasDerivAt_of_eq 0 hd (by simp)).mul_const (theta T s 0)
  have eq : theta L s ∘ (fun u : ℝ => q + u • v) =
      fun u : ℝ => theta S s (q + u • v) * theta T s 0 := by
    funext u
    have e : Orth (q + u • v) T := fun z hz => by
      rw [inner_add_left, real_inner_smul_left, hq z hz, hv z hz, mul_zero, zero_add]
    simpa using h.factor hs e (y := 0) (by simp [Orth]) (by simp)
  simp only [eq, he, zero_apply] at hL
  have e := hL.unique hS
  exact (mul_eq_zero.mp e.symm).resolve_right (theta_positive T hs 0).ne'

/-- This is an all-positive-time identity at a prescribed geometric set of
points. It will follow from good times, using both time expansions. -/
def Stationary (L : Submodule ℤ V) : Prop :=
  ∀ ⦃q⦄, Contact L q → ∀ s, 0 < s → dtheta L s q = 0

theorem Stationary.factor (H : Stationary L) (h : Split L S T) : Balanced S := by
  haveI : DiscreteTopology S := discrete_subperiod h.le
  intro q c d E hE
  obtain ⟨hc, hq⟩ := h.contact c
  let v := ∑ z ∈ E, (q - z)
  have hv : Orth v T := by
    intro z hz
    rw [show v = _ from rfl, sum_inner]
    refine sum_eq_zero fun x hx => ?_
    rw [inner_sub_left, hq _ hz, h.ortho x ((hE x).mp hx).1 z hz, sub_zero]
  have hi (s) (hs : 0 < s) : (distanceSeries S q v).value s = 0 := by
    have e := transverse_derivative h hq hv hs (H hc s hs)
    rw [dtheta_series S hs] at e
    exact (mul_eq_zero.mp e).resolve_left (by positivity)
  have he := (distanceSeries S q v).zero_iff.mp hi d
  rw [distanceSeries_mass S q v d E hE] at he
  exact inner_self_eq_zero.mp (show ⟪v, v⟫ = 0 from he)

theorem Stationary.flat (H : Stationary L) : FlatList L :=
  flat_of_balanced_factors (fun _ _ h => H.factor h)

theorem stationary_of_arbitrarily_narrow
    (H : ∃ᶠ s : ℝ in atTop, Radial L (theta L s)) : Stationary L := by
  intro q c s hs
  ext v
  have he : ∃ᶠ a : ℝ in atTop, (distanceSeries L q v).value a = 0 := by
    refine (H.and_eventually (eventually_gt_atTop 0)).mono ?_
    rintro t ⟨ht, hp⟩
    have hv : dtheta L t q v = 0 := by rw [contact_vanish L hp ht c]; rfl
    rw [dtheta_series L hp] at hv
    exact (mul_eq_zero.mp hv).resolve_left (by positivity)
  rw [dtheta_series L hs, (distanceSeries L q v).rigidity he s hs, mul_zero]
  rfl

/-- At physical time t, the periodized Euclidean heat kernel is
a positive constant (independent of the point) times this function. -/
def flatKernel (L : Submodule ℤ V) (t : ℝ) := theta L (4 * t)⁻¹

theorem flat_necessary_at_zero
    (H : ∃ᶠ t in 𝓝[>] (0 : ℝ), Radial L (flatKernel L t)) : FlatList L := by
  apply Stationary.flat
  apply stationary_of_arbitrarily_narrow
  rw [frequently_atTop]
  intro b
  have ht : Tendsto (fun t : ℝ => (4 * t)⁻¹) (𝓝[>] 0) atTop := by
    simp_rw [mul_inv_rev]
    exact tendsto_inv_nhdsGT_zero.atTop_mul_const (by norm_num)
  obtain ⟨t, h, ht⟩ := (H.and_eventually (ht.eventually (eventually_ge_atTop b))).exists
  exact ⟨_, ht, h⟩
end
end PolarHeat
