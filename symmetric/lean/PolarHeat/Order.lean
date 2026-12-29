/-
The chamber theorem for the actual Gaussian series at all positive
times. No boundary integrals, Hopf lemma or strict interior assumption
on the ray are used.
-/
import PolarHeat.Chamber
import PolarHeat.Ray

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

namespace Chamber

open Gaussian

variable {L : Submodule ℤ V} [DiscreteTopology L] (D : Chamber L)
    {s : ℝ} {v x : V}

lemma nonpos (hs : 0 < s) (hv : v ∈ D.directions) (hx : x ∈ D.K) :
    tilted L s v x ≤ 0 := by
  by_contra! hp
  obtain ⟨d, hd, hl, hb⟩ := D.size
  have hR (y) (hy : y ∈ D.K) : ‖y‖ ≤ sqrt d :=
    (sq_le_sq₀ (norm_nonneg _) (sqrt_nonneg _)).mp
      (by rw [sq_sqrt hd.le]; exact hb y hy.1 hy.2)
  have ha (y) (hy : y ∈ D.K) (w) (hw : w ∈ D.directions) : 0 ≤ ⟪y,w⟫ :=
    D.acute _ (D.along y hy.1 hy.2) _ hw.1
  have hg (y) (hy : y ∈ D.K) (z) (hz : z ∈ L) (hne : z ≠ 0) :
      d / 8 ≤ ‖y - z‖ ^ 2 := separated (hb y hy.1 hy.2) (hl z hz hne)
  obtain ⟨t, ht, p, hp, y, hy, he, htime, hmax⟩ :=
    attain (by positivity : 0 < d / 8) D.compact D.directions_compact hR
      (fun _ hw => D.unit hw) ha hg hs hv hx hp
  obtain ⟨c, hc⟩ := D.interior
  have con : Continuous (tilted L t p) := by
    have eq : tilted L t p = fun z =>
        (t ^ (Module.finrank ℝ V + 1) / 2) * dtheta L t z p := funext (tilted_eq L ht p)
    rw [eq]
    exact continuous_const.mul ((dtheta_continuous L ht).clm_apply continuous_const)
  have hm : IsLocalMax (tilted L t p) y := by
    refine fold_max con hc D.finite hy.1 ?_
      (tilted_upper ht D.supported D.normals (D.inside _ hp.1) he
        (fun z hz hW => hmax p hp z ⟨hz,hW⟩))
    intro w hw hw' z
    have hn := D.at_wall ht hp he (fun u hu => hmax u hu y hy) hw hw'
    have hlin : w.linear p = p := by rw [w.linear_eq, hn]; simp
    simpa [hlin] using (D.allowed w hw).tilted_flip ht z p
  exact he.not_ge (no_peak L ht (D.unit hp) hm htime)

lemma direction (hs : 0 < s) (hv : v ∈ D.P) (hx : x ∈ D.K) :
    dtheta L s x v ≤ 0 := by
  by_cases h : v = 0
  · simp [h]
  have he := D.nonpos hs (D.normalize hv) hx
  rw [tilted_eq L hs, map_smul, smul_eq_mul] at he
  exact nonpos_of_mul_nonpos_right (nonpos_of_mul_nonpos_right he (by positivity))
    (inv_pos.mpr (norm_pos_iff.mpr h))

omit [FiniteDimensional ℝ V] [DiscreteTopology L] in
lemma scaled {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ D.K) : a • x ∈ D.K := by
  refine ⟨?_, D.W.smul_mem a hx.2⟩
  intro w hw
  have hn : w.cut ≤ 0 := by
    rcases (D.allowed _ hw).1 with e | ⟨e, -⟩
    · simp [Mirror.cut, e]
    · rw [Mirror.cut, e]
      nlinarith [sq_nonneg ‖w.n‖]
  rw [Mirror.Holds, real_inner_smul_right]
  exact (show w.cut ≤ a * w.cut by nlinarith [ha.2]).trans
    (mul_le_mul_of_nonneg_left (hx.1 w hw) ha.1)

lemma along_ray (hs : 0 < s) (hx : x ∈ D.K) :
    AntitoneOn (fun a : ℝ => theta L s (a • x)) (Set.Icc 0 1) := by
  have he (a : ℝ) : HasDerivAt (fun t : ℝ => theta L s (t • x))
      (dtheta L s (a • x) x) a := by
    have h : HasDerivAt (fun t : ℝ => t • x) x a := by
      simpa using (hasDerivAt_id' a).smul_const x
    exact (theta_deriv L hs (a • x)).comp_hasDerivAt a h
  exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ..)
    (fun t _ => (he t).continuousAt.continuousWithinAt)
    (fun t _ => (he t).hasDerivWithinAt)
    (fun _ ht => D.direction hs (D.along x hx.1 hx.2) (D.scaled (interior_subset ht) hx))



include D in
theorem radial (hs : 0 < s) : Radial L (theta L s) := by
  intro x hx
  obtain ⟨c, hc⟩ := D.interior
  obtain ⟨y, hy, hyW, he⟩ := fold_global hs hc D.normals D.allowed
    (project_cell D.supported hx) (D.W.starProjection_apply_mem x)
  have hf (a : ℝ) : theta L s (a • x) =
      bell s (a • (x - D.W.starProjection x)) * theta L s (a • y) := by
    rw [theta_split D.supported, map_smul, smul_sub, he]
  intro a ha b hb hab
  dsimp only
  rw [hf, hf]
  refine mul_le_mul ?_ (D.along_ray hs ⟨hy,hyW⟩ ha hb hab) (theta_positive L hs _).le (exp_pos _).le
  rw [bell, bell, exp_le_exp, norm_smul, norm_smul, Real.norm_of_nonneg ha.1,
    Real.norm_of_nonneg hb.1]
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hs.le)
  exact pow_le_pow_left₀ (mul_nonneg ha.1 (norm_nonneg _))
    (mul_le_mul_of_nonneg_right hab (norm_nonneg _)) _

end Chamber
end
end PolarHeat
