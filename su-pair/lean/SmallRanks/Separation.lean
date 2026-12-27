/-
After multiplication by the first spectral rate the gap from the
pole stays strictly positive at the end of compactified time. Thus
any fixed off-pole point can be separated from one neighborhood of
the pole for all t above any specified positive threshold.
-/
import SmallRanks.Strict
import CommonRay.UniformValue
import CommonRay.Large

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.SmallRanks
noncomputable section

open Turns Weyl MatrixHeat

open Wronskians CommonRay
variable {n : ℕ} {a : ℝ} {x : SU n}

theorem trace_gap (u : Vec n) (hu : ∑ i, u i = 0) :
    MatrixHeat.gap (diag u hu) = n - cosine u := by
  change (n:ℝ) - (point u).trace.re = _
  rw [point,Matrix.trace_diagonal,Complex.re_sum,← real_trace]
  simp only [traceWave,Complex.re_sum,Function.comp_apply,show Weyl.oscillation 1 = phase from funext zeta_phase]

theorem all_gaps (hn : 2 ≤ n) (ha : 0 < a) (hx : x ≠ 1) (q : Time) :
    let hp : 0 < n := by omega
    groupValue hp a q x < groupValue hp a q 1 := by
  have hp : 0 < n := by omega
  apply sub_neg.mp
  rcases either a q with rfl|⟨t,ht,rfl⟩
  · obtain ⟨u,hu,U,he⟩ := coordinates x.property
    have h0 : Coordinates (1:SU n).val 0 :=
      ⟨by simp,1,by change (1:Mat n)*1 = 1*point 0;rw [point_zero]⟩
    rw [group_eq hp a _ x ⟨hu,U,he⟩,group_eq hp a _ 1 h0]
    change flat hp a limitTime u < 0
    rw [flat_limit hn ha hu]
    have h1 : 0 < MatrixHeat.gap x :=
      lt_of_le_of_ne (MatrixHeat.gap_nonneg _) (fun e => hx (gap_zero x e.symm))
    rw [gap_class x (diag u hu) U he,trace_gap] at h1
    exact mul_neg_of_pos_of_neg (multiplicity_pos hn ha) (by linarith)
  rw [group_difference hn ha ht x]
  exact mul_neg_of_pos_of_neg (factor_pos _ _ _)
    (sub_neg.mpr (peak_strict hp (ha.trans_le ht) hx))

theorem compact_gap {A : Type} [TopologicalSpace A] (p : A) (F : A → Time → ℝ)
    (h1 : Continuous (fun z : A × Time => F z.1 z.2)) (hf : ∀ q, 0 < F p q) :
    ∃ r, 0 < r ∧ ∀ᶠ y in 𝓝 p, ∀ v : Time, r < F y v := by
  have h2 : Continuous (F p) := h1.comp (continuous_const.prodMk continuous_id)
  obtain ⟨q,_,hm⟩ := isCompact_univ.exists_isMinOn
    ⟨limitTime,Set.mem_univ _⟩ h2.continuousOn
  let r := F p q / 2
  have hq := hf q
  refine ⟨r,half_pos hq,?_⟩
  have he : ∀ᶠ y in 𝓝 p, ∀ v ∈ Set.univ, r < F y v := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro v hv
    have hl : r < F p v := (half_lt_self hq).trans_le (hm hv)
    exact (h1.tendsto (p,v)).eventually (lt_mem_nhds hl)
  filter_upwards [he] with y hy using fun v => hy v (Set.mem_univ _)

theorem scaled_gap (hn : 2 ≤ n) (ha : 0 < a) (x y : SU n) {t : ℝ} (ht : a ≤ t) :
    let hp : 0 < n := by omega
    groupValue hp a (index ht) y - groupValue hp a (index ht) x =
      CommonRay.factor n a t * (density t y - density t x) := by
  have hx := group_difference hn ha ht x
  have hy := group_difference hn ha ht y
  dsimp only at hx hy ⊢
  linear_combination hy - hx

theorem scale_bound {r t A : ℝ} (hr : 0 < r) (hl : r ≤ CommonRay.factor n a t * A) :
    fast n t ≤ CommonRay.factor n a 0 / r * A := by
  have heq : CommonRay.factor n a t * fast n t = CommonRay.factor n a 0 := by
    rw [CommonRay.factor,CommonRay.factor,fast,mul_right_comm,← exp_add]
    ring_nf
  rw [← heq,div_mul_eq_mul_div,le_div_iff₀ hr]
  exact le_trans (mul_le_mul_of_nonneg_left hl (show 0 ≤ fast n t from (exp_pos _).le))
    (le_of_eq (by ring))

set_option maxHeartbeats 650000 in
theorem separate_at_infinity (hn : 2 ≤ n) (ha : 0 < a) (hx : x ≠ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y : SU n in 𝓝 1, ∀ t, a ≤ t →
      fast n t ≤ C * (density t y - density t x) := by
  have hp : 0 < n := by omega
  let F := fun (y : SU n) q => groupValue hp a q y - groupValue hp a q x
  have hc := group_cont hp ha
  have h1 : Continuous (fun z : SU n × Time => F z.1 z.2) :=
    (hc.comp continuous_swap).sub (hc.comp (continuous_snd.prodMk continuous_const))
  obtain ⟨r,hr,he⟩ := compact_gap 1 F h1 (fun q => sub_pos.mpr (all_gaps hn ha hx q))
  refine ⟨CommonRay.factor n a 0/r,div_pos (factor_pos _ _ _) hr,?_⟩
  filter_upwards [he] with y hy
  intro t ht
  exact scale_bound hr ((hy (index ht)).le.trans_eq (scaled_gap hn ha x y ht))

end
end HeatKernel.FirstFoot.SmallRanks
