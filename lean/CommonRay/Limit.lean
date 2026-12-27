/-
The strict sign at the added time. Only the cosine of the single
middle angle has zero derivative at the projection. All the other
angles contribute with the same strict sign.
-/
import CommonRay.Wall

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Gaussian Lattice RayCount Laurent Contour Sampling

variable {n : ℕ}

variable {d : ℕ} {a : ℝ}

theorem projection_bounds (hd : 2 ≤ d) :
    0 < projection d ∧ 2 * projection d < 1 := by
  have hm : (2:ℝ) < ((d+1:ℕ):ℝ) := by exact_mod_cast (show 2 < d+1 by omega)
  simp only [projection,← mul_div_assoc,mul_one]
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr hm⟩

theorem projection_center (d : ℕ) :
    Radial.center d (projection d) = projection d := by
  simp only [projection,Radial.center,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

theorem lift_cosine (d : ℕ) (y : ℝ) :
    cosine (Radial.lift d y) = cos (2*π*(y-Radial.center d y)) +
      ((d:ℝ)+1)*cos (2*π*(Radial.center d y)) := by
  simp only [cosine,Radial.lift,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,mul_neg,Real.cos_neg,mul_one_sub,Real.cos_two_pi_sub]
  ring

theorem cosine_slope (d : ℕ) :
    HasDerivAt (fun y => cosine (Radial.lift d y))
      (-(((d:ℝ)+1) * sin (2*π*projection d) * (2*π/((d:ℝ)+2)))) (projection d) := by
  have hc : HasDerivAt (Radial.center d) (1/((d:ℝ)+2)) (projection d) :=
    ((hasDerivAt_id' _).const_add _).div_const _
  have hh := (((hasDerivAt_id' _).sub hc).const_mul (2*π)).cos.add
    ((hc.const_mul (2*π)).cos.const_mul ((d:ℝ)+1))
  simp only [lift_cosine]
  apply hh.congr_deriv
  simp only [Pi.sub_apply,projection_center,sub_self,mul_zero,sin_zero,neg_zero,zero_mul,zero_add]
  ring

theorem infinity_edge (hd : 2 ≤ d) (ha : 0 < a) :
    edge d a limitTime (projection d) < 0 := by
  obtain ⟨hp,hl⟩ := projection_bounds hd
  have hs : 0 < sin (2*π*projection d) := sin_pos_of_pos_of_lt_pi (by positivity)
    (by nlinarith [mul_lt_mul_of_pos_left hl pi_pos])
  have hc := ((cosine_slope d).sub_const ((d+2:ℕ):ℝ)).const_mul (multiplicity a (d+2))
  have he : (fun y => trial d a limitTime y 1) = fun y =>
      multiplicity a (d+2) * (cosine (Radial.lift d y) - ((d+2:ℕ):ℝ)) := by
    funext y
    rw [trial,one_smul,flat_limit (by omega) ha (Radial.trace_zero d y)]
  have hh := edge_deriv d ha limitTime (projection d)
  rw [he] at hh
  rw [hh.unique hc]
  exact mul_neg_of_pos_of_neg (multiplicity_pos (by omega) ha) (neg_neg_of_pos (by positivity))

theorem by_finite (a : ℝ) {f g : Time → ℝ} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ t, ∀ hat : a ≤ t, f (index hat) = g (index hat)) (q : Time) : f q = g q := by
  rcases either a q with rfl|⟨t,hat,rfl⟩
  · let z := Set.projIcc (0:ℝ) 1 zero_le_one
    have hz : Tendsto z (𝓝[>] 0) (𝓝 limitTime) := by
      have hw : z 0 = limitTime := Set.projIcc_of_mem zero_le_one ⟨le_rfl,zero_le_one⟩
      rw [← hw]
      exact continuous_projIcc.continuousWithinAt
    refine tendsto_nhds_unique_of_eventuallyEq ((hf.tendsto _).comp hz)
      ((hg.tendsto _).comp hz) ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    have hv : (z x).val = x := congrArg Subtype.val (Set.projIcc_of_mem zero_le_one
      (show x ∈ Set.Icc (0:ℝ) 1 from ⟨hx.1.le,hx.2.le⟩))
    change f (z x) = g (z x)
    rcases either a (z x) with hh|⟨t,hat,h⟩
    · rw [hh] at hv
      exact hx.1.ne hv |>.elim
    rw [h,he t hat]
  exact he _ _

theorem radial_identity (d : ℕ) (ha : 0 < a) (q : Time)
    {y : ℝ} (hy : 0 < y) (hu : y < 1) :
    radial d a q y 1 = (y-projection d) * edge d a q y := by
  have hr : Continuous (fun v => radial d a v y 1) :=
    (radial_cont d ha y).comp (f := fun v : Time => (v,1)) (continuous_id.prodMk continuous_const)
  have he : Continuous (fun v => edge d a v y) :=
    (edge_cont d ha).comp (f := fun v : Time => (v,y)) (continuous_id.prodMk continuous_const)
  exact by_finite a hr (continuous_const.mul he) (fun _ hat => finite_identity d ha hat hy hu) q

end
end HeatKernel.FirstFoot.CommonRay
