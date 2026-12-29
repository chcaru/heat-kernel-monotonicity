/-
Concentration of the normalized cone Gaussian, also for uniformly moving multipliers.
-/
import PolarHeat.CutoffControl

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Face
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {X : Type} [TopologicalSpace X]

variable {P : Patch V X} {t u r ε τ a b A L : ℝ}

namespace Patch


def Integral (P : Patch V X) (u : ℝ) (f : C(X,ℝ)) :=
  P.E.val (P.gaussian u * f)

lemma small_gaussian (h : P.Bounds) {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C)
    {η : ℝ} (he : 0 < η) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ x, δ ≤ ‖P.y x‖ → P.gaussian u x * C ≤ η := by
  have hv := Bridge.exponential_decay (show 0 < δ^2/2 by positivity)
  filter_upwards [h.scale _ (show 0 < δ^2/2 by positivity),self_mem_nhdsWithin,
    (hv.mul_const C).eventually (gt_mem_nhds (show 0*C < η by simpa using he))]
      with u hs hu hh x hx
  have hp : 0 < u := hu
  have hb := (sq_le_sq₀ hδ.le (norm_nonneg _) |>.mpr hx)
  apply le_trans _ hh.le
  apply mul_le_mul_of_nonneg_right _ hC.le
  refine (mul_le_mul_of_nonneg_right hs (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  field_simp
  linarith

variable [CompactSpace X]

lemma uniform_at_base (h : ∀ x, P.y x = 0 → x = P.base) (f : C(X,ℝ)) {η : ℝ} (he : 0 < η) :
    ∃ δ, 0 < δ ∧ ∀ x, ‖P.y x‖ < δ → |f x - f P.base| ≤ η := by
  let S := {x | η ≤ |f x - f P.base|}
  have hs : IsCompact S := (isClosed_le continuous_const
    ((f.continuous.sub continuous_const).abs)).isCompact
  by_cases hn : S.Nonempty
  · obtain ⟨z,hz,hm⟩ := hs.exists_isMinOn hn P.y.continuous.norm.continuousOn
    have hp : P.y z ≠ 0 := fun e => by
      have hx := h z e
      simp [S,hx,not_le.mpr he] at hz
    refine ⟨_,norm_pos_iff.mpr hp,fun x hx => le_of_not_gt fun e => ?_⟩
    exact hx.not_ge (hm (show x ∈ S from e.le))
  exact ⟨1,one_pos,fun x _ => le_of_not_gt fun e => hn ⟨x,e.le⟩⟩


set_option maxHeartbeats 500000 in
lemma moving_limit {f : ℝ → C(X,ℝ)} {g : C(X,ℝ)} (h : P.Bounds)
    (hs : ∀ x, P.y x = 0 → x = P.base)
    (hn : Tendsto (fun u => P.E.val (P.gaussian u)) (𝓝[>] 0) (𝓝 1))
    (hf : Tendsto f (𝓝[>] 0) (𝓝 g)) :
    Tendsto (fun u => P.Integral u (f u)) (𝓝[>] 0) (𝓝 (g P.base)) := by
  let m := fun u => P.E.val (P.gaussian u)
  have hl : Tendsto (fun u => g P.base * m u) (𝓝[>] 0) (𝓝 (g P.base)) := by
    simpa [m] using! hn.const_mul (g P.base)
  refine (tendsto_iff_dist_tendsto_zero.mpr ?_)
  rw [Metric.tendsto_nhds]
  intro η hη
  have hε : 0 < η/10 := by positivity
  obtain ⟨δ,hδ,hd⟩ := uniform_at_base hs g hε
  have hC : 0 < ‖g‖+|g P.base|+1 := by positivity
  filter_upwards [small_gaussian h hδ hC hε,
    hf.eventually (Metric.ball_mem_nhds _ (lt_min hε zero_lt_one)),
    hn.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2)),
    hl.eventually (Metric.ball_mem_nhds _ hε),self_mem_nhdsWithin] with u hb hu hm hh ht
  have hf' (x : X) : |f u x-g x| < min (η/10) 1 := by
    have hh := (f u-g).norm_coe_le_norm x
    rw [Real.norm_eq_abs,ContinuousMap.sub_apply] at hh
    exact hh.trans_lt (by rwa [← dist_eq_norm])
  have ha (x) : |(P.gaussian u * f u - (g P.base) • P.gaussian u) x| ≤
      2*(η/10)*P.gaussian u x + η/10 := by
    simp only [ContinuousMap.sub_apply,ContinuousMap.mul_apply,ContinuousMap.smul_apply,smul_eq_mul]
    have hp := P.positive_gaussian ht x
    rw [mul_comm (g P.base),← mul_sub,abs_mul,abs_of_pos hp]
    rcases lt_or_ge ‖P.y x‖ δ with hx|hx
    · have he := hd x hx
      have hf₀ := (lt_min_iff.mp (hf' x)).1
      have ha₀ : |f u x-g P.base| ≤ 2*(η/10) := by
        rw [abs_le];constructor <;> linarith [abs_le.mp he,abs_lt.mp hf₀]
      rw [mul_comm]
      exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right ha₀ hp.le) hε.le
    apply le_add_of_nonneg_of_le (by positivity)
    apply le_trans _ (hb x hx)
    apply mul_le_mul_of_nonneg_left _ hp.le
    have hq : |g x| ≤ ‖g‖ := by simpa using g.norm_coe_le_norm x
    have hf₀ := (lt_min_iff.mp (hf' x)).2
    rw [abs_le];constructor <;> linarith [abs_le.mp hq,abs_lt.mp hf₀,abs_le.mp (le_refl |g P.base|)]
  have he := P.E.weighted ha
  rw [map_sub,map_smul,smul_eq_mul] at he
  rw [Real.dist_eq] at hh
  rw [Real.dist_eq,Real.dist_eq,sub_zero,abs_abs,Integral]
  unfold m at hh
  have ht₀ := mul_lt_mul_of_pos_left hm hη
  rw [abs_lt]
  constructor <;> linarith [abs_le.mp he,abs_lt.mp hh]

end Patch
end
end PolarHeat.Face
