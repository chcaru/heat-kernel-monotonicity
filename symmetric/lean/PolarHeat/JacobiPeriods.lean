/-
At every return to the pole, metric doubling is exact. No active Jacobi direction can lose length.
-/
import PolarHeat.MetricRoots

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE MeasureTheory Metric Module Deck

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {X : Type} [MetricSpace X] {L : Submodule ℤ V}
    {M : LocalFlats X L} {T : Transvection M} {x : V}

attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite


namespace JacobiFrame

lemma quadratic (J : JacobiFrame R) (x : V) (v : J.E) (t : ℝ) :
    J.form x (t • v) = t^2 * J.form x v := by
  simp only [form,map_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,mul_add,mul_sum]
  congr 1
  exact sum_congr rfl (fun _ _ => by ring)

lemma half_strict {u : ℝ} (h : sin u ≠ 0) : sinc (2*u)^2 < sinc u^2 := by
  have hu : u ≠ 0 := fun e => h (by simp [e])
  have h₀ : sinc u ≠ 0 := by rw [sinc_of_ne_zero hu];exact div_ne_zero h hu
  have he : sinc (2*u) = sinc u * cos u := by
    rw [sinc_of_ne_zero (mul_ne_zero two_ne_zero hu),sinc_of_ne_zero hu,sin_two_mul]
    field_simp
  rw [he,mul_pow]
  exact mul_lt_of_lt_one_right (sq_pos_of_ne_zero h₀)
    (by linarith [sin_sq_add_cos_sq u,sq_pos_of_ne_zero h])

theorem defect (J : JacobiFrame R) (i : ι) (hi : 0 < (R i).m)
    (h : sin (π * ⟪(R i).a,x⟫) ≠ 0) : ∃ v : J.E, J.form (x+x) v < J.form x v := by
  have hr : 0 < finrank ℝ (J.root i) := by
    rw [← J.rank] at hi
    exact_mod_cast hi
  haveI := finrank_pos_iff.mp hr
  obtain ⟨v,hv⟩ := exists_ne (0 : J.root i)
  have he : ‖(J.root i).starProjection (v : J.E)‖^2 > 0 := by
    rw [Submodule.starProjection_eq_self_iff.mpr v.property]
    exact pow_pos (norm_pos_iff.mpr (fun e => hv (Subtype.ext e))) 2
  refine ⟨v,?_⟩
  unfold form
  apply add_lt_add_right
  simp_rw [inner_add_right,← two_mul,← mul_assoc,mul_comm π (2:ℝ),mul_assoc]
  apply sum_lt_sum
  · intro j _
    exact mul_le_mul_of_nonneg_right (half_angle _) (sq_nonneg _)
  exact ⟨i,mem_univ _,mul_lt_mul_of_pos_right (half_strict h) he⟩

end JacobiFrame

namespace RadialMetric
variable (D : RadialMetric R T)

lemma scaled (x : V) (v : D.J.E) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      |dist (D.endpoint (D.J.axis x + t • v)) (T.chart x)^2 - t^2 * D.J.form x v| ≤
        ε * (t^2 * ‖v‖^2) := by
  have ht : Tendsto (fun t : ℝ => t • v) (𝓝[>] 0) (𝓝 0) := by
    simpa using! (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0:ℝ))
      ((continuous_id.smul (continuous_const (y := v))).tendsto 0))
  filter_upwards [ht.eventually (D.jacobi x ε he)] with t hh
  simpa only [JacobiFrame.quadratic,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] using hh

theorem no_defect (hx : T.chart x = T.pole) (v : D.J.E) :
    D.J.form x v ≤ D.J.form (x+x) v := by
  by_contra! h
  have h₁ : ∀ᶠ ε in 𝓝[>] (0:ℝ),
      2*ε*‖v‖^2 < D.J.form x v - D.J.form (x+x) v :=
    (show Continuous (fun ε : ℝ => 2*ε*‖v‖^2) by fun_prop).continuousWithinAt
      (gt_mem_nhds (by simpa using sub_pos.mpr h))
  obtain ⟨ε,he,he'⟩ := (h₁.and self_mem_nhdsWithin).exists
  change 0 < ε at he'
  have h₂ : ∀ᶠ t in 𝓝[>] (0:ℝ),
      t^2 * D.J.form x v + ε * (t^2 * ‖v‖^2) < T.S.r^2 :=
    (show Continuous (fun t : ℝ => t^2 * D.J.form x v + ε * (t^2 * ‖v‖^2))
      by fun_prop).continuousWithinAt (gt_mem_nhds (by simpa using pow_pos T.S.positive 2))
  have hdup := (show Tendsto (fun t : ℝ => 2*t) (𝓝[>] 0) (𝓝[>] 0) from
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using!
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0:ℝ))
        ((show Continuous (fun t : ℝ => 2*t) by fun_prop).tendsto 0)),
      by filter_upwards [self_mem_nhdsWithin] with u hu; exact mul_pos two_pos (show 0 < u from hu)⟩)
  obtain ⟨t,h₃,h₄,h₅,ht⟩ := ((D.scaled x v he').and
    ((hdup.eventually (D.scaled (x+x) v he')).and (h₂.and self_mem_nhdsWithin))).exists
  change 0 < t at ht
  rw [hx] at h₃
  have hd : dist (D.endpoint (D.J.axis x+t • v)) T.pole < T.S.r :=
    lt_of_pow_lt_pow_left₀ 2 T.S.positive.le (by linarith [(abs_le.mp h₃).2])
  have ht' := T.S.opposite _ _ hd
  rw [D.double,add_add_add_comm,← map_add,← add_smul,← two_mul,dist_comm T.pole] at ht'
  rw [← RadialMetric.double_flat (T := T) x,hx,T.S.center,ht'] at h₄
  linarith only [(abs_le.mp h₃).1,(abs_le.mp h₄).2,
    mul_lt_mul_of_pos_left he (pow_pos ht 2)]

end RadialMetric
end
end PolarHeat
