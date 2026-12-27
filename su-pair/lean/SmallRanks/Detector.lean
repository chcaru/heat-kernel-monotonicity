/-
Powers of a single continuous nonnegative function with a strict
maximum at the identity test the sign of a continuous density there.
-/
import SmallRanks.Moment

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.SmallRanks
noncomputable section

open Turns Weyl MatrixHeat

open MeasureTheory

variable {n : ℕ} {g W : SU n → ℝ}

theorem positive_integral (hn : 0 < n) (hg : Continuous g) (hp : ∀ x, 0 ≤ g x)
    (hq : 0 < g 1) : 0 < ∫ x, g x ∂haar hn := by
  refine lt_of_le_of_ne (integral_nonneg hp) fun h => ?_
  have he := (integral_eq_zero_iff_of_nonneg hp (haar_integrable hn hg)).mp h.symm
  exact hq.ne' (congrFun ((hg.ae_eq_iff_eq (haar hn) continuous_zero).mp he) 1)

theorem power_gap (hn : 0 < n) (hg : Continuous g) (hw : Continuous W)
    (hp : ∀ x, 0 ≤ W x) (hm : 0 < W 1) (hu : ∀ x, W 1 ≤ W x → x = 1) (ht : 0 < g 1) :
    ∃ a : ℝ, 0 ≤ a ∧ a < W 1 ∧ ∀ x, g x ≤ 0 → W x ≤ a := by
  letI := su_compact hn
  let S := {x | g x ≤ 0}
  have hs : IsCompact S := (isClosed_le hg continuous_const).isCompact
  rcases S.eq_empty_or_nonempty with he|he
  · exact ⟨0,le_rfl,hm,fun x hx =>
      False.elim (Set.notMem_empty x (he ▸ (show x ∈ S from hx)))⟩
  obtain ⟨x,hx,hmax⟩ := hs.exists_isMaxOn he hw.continuousOn
  exact ⟨W x,hp x,lt_of_not_ge (fun h => ht.not_ge (hu x h ▸ (show g x ≤ 0 from hx))),
    fun _ hy => hmax hy⟩

theorem detect (hn : 0 < n) (hg : Continuous g) (hw : Continuous W)
    (hp : ∀ x, 0 ≤ W x) (hm : 0 < W 1) (hu : ∀ x, W 1 ≤ W x → x = 1) (ht : 0 < g 1) :
    ∃ k : ℕ, 0 < ∫ x, g x * (W x)^k ∂haar hn := by
  letI := su_compact hn
  obtain ⟨a,ha,ha',hga⟩ := power_gap hn hg hw hp hm hu ht
  obtain ⟨r,hr,hr'⟩ := exists_between ha'
  have hpos := ha.trans_lt hr
  obtain ⟨v,_,hv⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hg.abs.continuousOn
  let f := fun x => max 0 (min (g x) (W x-r))
  have hc : Continuous f := by unfold f;fun_prop
  have hf := positive_integral hn hc (fun x => le_max_left _ _)
    (lt_max_of_lt_right (lt_min ht (sub_pos.mpr hr')))
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg ha hpos.le)
    ((div_lt_one hpos).mpr hr)).const_mul |g v|
  simp only [mul_zero] at hlim
  obtain ⟨k,hk⟩ := (hlim.eventually (gt_mem_nhds hf)).exists
  have hd : Continuous (fun x => g x * (W x/r)^k) := by fun_prop
  have hi := integral_mono (haar_integrable hn hc)
    ((haar_integrable hn hd).fun_add (integrable_const (|g v| * (a/r)^k)))
    (fun x => peak_bound (hp x) hpos ha (hv (Set.mem_univ x)) (hga x) k)
  rw [integral_add (haar_integrable hn hd) (integrable_const _),integral_const,
    probReal_univ,one_smul] at hi
  have hy := (lt_add_iff_pos_left _).mp (hk.trans_le hi)
  simp only [div_pow,← mul_div_assoc,integral_div] at hy
  refine ⟨k,?_⟩
  rwa [lt_div_iff₀ (pow_pos hpos k),zero_mul] at hy

end
end HeatKernel.FirstFoot.SmallRanks
