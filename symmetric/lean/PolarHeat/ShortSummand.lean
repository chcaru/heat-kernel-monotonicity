/-
Differentiating the squared transverse projection keeps a short product inside its summand.
-/
import PolarHeat.CommutingSummand
import PolarHeat.ShortVelocity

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

variable (q : M.Orbit X) {U V : H →L[ℝ] H} {x : X} {F : Submodule ℝ T} (h : M.Flat F)

namespace Normal

variable {q} (d : q.Normal) {a b c w : T} {t : ℝ} [FiniteDimensional ℝ T]

open Submodule

theorem mix_mem {D : Submodule ℝ T} (s : M.Summand D) (ha : a ∈ D) (hb : b ∈ D)
    (h : ‖a‖ + ‖b‖ < d.r) : d.mix a b ∈ D := by
  let f := fun t : ℝ => ‖d.curve a b t - D.starProjection (d.curve a b t)‖^2
  have hd (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) : HasDerivAt f 0 u := by
    have hi : ‖a‖ + ‖u • b‖ < d.r := by
      rw [norm_smul,Real.norm_of_nonneg hu.1]
      nlinarith [hu.2,norm_nonneg b]
    let w := d.curve a b u - D.starProjection (d.curve a b u)
    have hw : w ∈ Dᗮ := sub_starProjection_mem_orthogonal _
    have he := d.velocity hi (s a ha w hw) (s b hb w hw) (s.residual _)
    have hg := (d.moving hi).1
    have hz := (hg.sub (D.starProjection.hasFDerivAt.comp_hasDerivAt u hg)).norm_sq
    change HasDerivAt f (2 * ⟪w,deriv (d.curve a b) u -
      D.starProjection (deriv (d.curve a b) u)⟫) u at hz
    rwa [inner_sub_right,he,real_inner_comm _ w,hw b hb,real_inner_comm _ w,
      hw _ (D.starProjection_apply_mem _),sub_self,mul_zero] at hz
  obtain ⟨u,-,he⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) zero_lt_one
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Set.Ioo_subset_Icc_self ht))
  have hz : d.curve a b 0 = a := by
    rw [curve,mix,zero_smul,M.point_zero]
    exact (d.near _ (by linarith [norm_nonneg b] : ‖a‖ < d.r)).2.1
  have h0 : f 0 = 0 := by simp [f,hz,starProjection_eq_self_iff.mpr ha]
  rw [h0,sub_zero,sub_zero,div_one] at he
  change 0 = ‖d.curve a b 1 - D.starProjection (d.curve a b 1)‖^2 at he
  rw [curve,one_smul] at he
  exact starProjection_eq_self_iff.mp (sub_eq_zero.mp (norm_eq_zero.mp
    (sq_eq_zero_iff.mp he.symm))).symm

end Normal

end Orbit
end SymmetricPair
end
end PolarHeat
