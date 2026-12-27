/-
If a continuous real weight is positive at every maximizer, a
sufficiently high peak power has positive integral against it.
Apply this to the negative of the torus density.
-/
import MatrixHeat.Localized

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

open Turns Weyl
open Wronskians
open scoped Matrix.Norms.L2Operator
open MeasureTheory

variable {n : ℕ} {u : Vec n} {t : ℝ}

theorem peak_detect (b : Fin n) {g W : Vec n → ℝ} (hg : Continuous g) (hw : Continuous W)
    (hp : ∀ x, 0 ≤ W x) (hu : u ∈ region b) (hm : 0 < W u)
    (ht : ∀ x ∈ region b, W u ≤ W x → 0 < g x) :
    ∃ k : ℕ, 0 < ∫ x, g x * (W x)^k ∂symCube b := by
  obtain ⟨a,ha,ha',hga⟩ := peak_gap b hg hw hp hm ht
  obtain ⟨r,hr,hr'⟩ := exists_between ha'
  have hpos := ha.trans_lt hr
  obtain ⟨v,_,hv⟩ := (region_compact b).exists_isMaxOn ⟨u,hu⟩ hg.abs.continuousOn
  let f := fun x => max 0 (min (g x) (W x-r))
  have hc : Continuous f := by unfold f; fun_prop
  have hf := sym_pos b hc (fun x => le_max_left _ _) hu
    (lt_max_of_lt_right (lt_min (ht u hu le_rfl) (sub_pos.mpr hr')))
  let A := (symCube b).real Set.univ
  have hlim := ((tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg ha hpos.le)
    ((div_lt_one hpos).mpr hr)).const_mul |g v|).const_mul A
  simp only [mul_zero] at hlim
  obtain ⟨k,hk⟩ := (hlim.eventually (gt_mem_nhds hf)).exists
  have hd : Continuous (fun x => g x * (W x/r)^k) := by fun_prop
  have hi := sym_mono b hc (hd.add continuous_const)
    (fun x hx => peak_bound (hp x) hpos ha (hv hx) (hga x hx) k)
  simp only [Pi.add_apply] at hi
  rw [integral_add (sym_int b hd) (integrable_const _),integral_const,smul_eq_mul] at hi
  have hy := (lt_add_iff_pos_left _).mp (hk.trans_le hi)
  simp only [div_pow,← mul_div_assoc,integral_div] at hy
  refine ⟨k,?_⟩
  rwa [lt_div_iff₀ (pow_pos hpos k),zero_mul] at hy

theorem rho_nonneg (b : Fin n) (ht : 0 < t) (hu : ∑ i, u i = 0) : 0 ≤ rho b t u := by
  obtain ⟨v,hv,he⟩ := region_rep b hu
  have eq : rho b t v = rho b t u := by
    rw [rho,rho,groupPoint_phase b (region_sum hv) hu he,delta_phase he]
  rw [← eq]
  by_contra! hn
  have hg : Continuous (fun x => -rho b t x) := (rho_cont b ht).neg
  have hh : ∀ x ∈ region b, peak v v ≤ peak v x → 0 < -rho b t x := by
    intro x hx hw
    rw [neg_pos,rho,groupPoint_phase b (region_sum hx) (region_sum hv) (peak_equal hw),
      delta_phase (peak_equal hw)]
    exact hn
  obtain ⟨k,hk⟩ := peak_detect b hg (peak_cont v) (peak_nonneg v) hv
    (peak_positive (by have := b.isLt; omega) v) hh
  simp only [neg_mul,integral_neg,neg_pos] at hk
  exact (peak_test b ht v k).not_gt hk

theorem density_nonneg (hn : 0 < n) (ht : 0 < t) (g : SU n) : 0 ≤ density t g := by
  let b : Fin n := ⟨0,hn⟩
  obtain ⟨v,hv,U,he⟩ := coordinates g.property
  have hd : density t g = density t (groupPoint b v) := by
    apply density_conjugate hn ht _ _ U
    change g.val * (U:Mat n) = (U:Mat n) * point (chart b v)
    rw [chart_fixed b hv,he]
  rw [hd,← abs_eq_self]
  let f := fun y => density t (groupPoint b y)
  have hc : Continuous f := (density_cont hn ht).comp (groupPoint_cont b)
  apply Complex.ofReal_injective
  refine diagonal_extension hn (Complex.continuous_ofReal.comp hc.abs)
    (Complex.continuous_ofReal.comp hc) ?_ hv
  intro y hy
  by_cases h : delta y = 0
  · simp [h]
  have hs : 0 ≤ f y * ‖delta y‖^2 := rho_nonneg b ht hy
  have hf := nonneg_of_mul_nonneg_left hs (pow_pos (norm_pos_iff.mpr h) 2)
  simp only [Function.comp_apply,abs_eq_self.mpr hf]

end
end HeatKernel.FirstFoot.MatrixHeat
