/-
An elementary uniqueness test for a continuous density on a compact
region. High powers of W separate a point from the closed set where
the tested real part has the wrong sign.
-/
import FirstFoot.WeylSymmetricCube

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Weyl
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {n : ℕ} {t : ℝ} {u : Vec n}

open MeasureTheory

theorem peak_gap (b : Fin n) {g W : Vec n → ℝ} (hg : Continuous g) (hw : Continuous W)
    (hp : ∀ x, 0 ≤ W x) (hm : 0 < W u)
    (ht : ∀ x ∈ region b, W u ≤ W x → 0 < g x) :
    ∃ a : ℝ, 0 ≤ a ∧ a < W u ∧ ∀ x ∈ region b, g x ≤ 0 → W x ≤ a := by
  let S := region b ∩ {x | g x ≤ 0}
  have hs : IsCompact S :=
    (region_compact b).inter_right (isClosed_le hg continuous_const)
  rcases S.eq_empty_or_nonempty with he|he
  · exact ⟨0,le_rfl,hm,fun x hx hn =>
      False.elim (Set.notMem_empty x (he ▸ (show x ∈ S from ⟨hx,hn⟩)))⟩
  obtain ⟨x,hx,hmax⟩ := hs.exists_isMaxOn he hw.continuousOn
  exact ⟨W x,hp x,lt_of_not_ge (fun h => (ht x hx.1 h).not_ge hx.2),
    fun y hy hn => hmax (show y ∈ S from ⟨hy,hn⟩)⟩

theorem peak_bound {g W a r M : ℝ} (hw : 0 ≤ W) (hr : 0 < r)
    (ha : 0 ≤ a) (hg : |g| ≤ M) (ht : g ≤ 0 → W ≤ a) (k : ℕ) :
    max 0 (min g (W-r)) ≤ g * (W/r)^k + M * (a/r)^k := by
  have hm := le_trans (abs_nonneg g) hg
  rcases le_total g 0 with hn|hn
  · rw [max_eq_left ((min_le_left _ _).trans hn)]
    rw [add_comm,← neg_le_iff_add_nonneg,← neg_mul]
    exact mul_le_mul (neg_le_abs g |>.trans hg)
      (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (ht hn) hr.le) k)
      (by positivity) hm
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  have hx : 0 ≤ g * (W/r)^k := by positivity
  refine max_le hx ?_
  rcases le_total W r with h|h
  · exact (min_le_right _ _).trans ((sub_nonpos.mpr h).trans hx)
  exact (min_le_left _ _).trans (le_mul_of_one_le_right hn
    (one_le_pow₀ ((one_le_div hr).mpr h)))

theorem peak_impossible (b : Fin n) {g W : Vec n → ℝ} (hg : Continuous g) (hw : Continuous W)
    (hp : ∀ x, 0 ≤ W x) (hu : u ∈ region b) (hm : 0 < W u)
    (ht : ∀ x ∈ region b, W u ≤ W x → 0 < g x)
    (hz : ∀ k : ℕ, (∫ x, g x * (W x)^k ∂symCube b) = 0) : False := by
  obtain ⟨a,ha,ha',hga⟩ := peak_gap b hg hw hp hm ht
  obtain ⟨r,hr,hr'⟩ := exists_between ha'
  have hpos := ha.trans_lt hr
  obtain ⟨v,_,hv⟩ := (region_compact b).exists_isMaxOn ⟨u,hu⟩ hg.abs.continuousOn
  let f := fun x => max 0 (min (g x) (W x-r))
  have hc : Continuous f := by unfold f; fun_prop
  have hf := sym_pos b hc (fun x => le_max_left _ _) hu
    (lt_max_of_lt_right (lt_min (ht u hu le_rfl) (sub_pos.mpr hr')))
  let M := |g v|
  let A := (symCube b).real Set.univ
  have he (k : ℕ) : (∫ x, f x ∂symCube b) ≤ A * (M*(a/r)^k) := by
    have hd : Continuous (fun x => g x * (W x/r)^k) := by fun_prop
    have hi := sym_mono b hc (hd.add continuous_const)
      (fun x hx => peak_bound (hp x) hpos ha (hv hx) (hga x hx) k)
    have hz' : (∫ x, g x * (W x/r)^k ∂symCube b) = 0 := by
      simp only [div_pow,← mul_div_assoc,integral_div,hz k,zero_div]
    simp only [Pi.add_apply] at hi
    rw [integral_add (sym_int b hd) (integrable_const _),integral_const,hz',
      zero_add,smul_eq_mul] at hi
    exact hi
  have hlim := ((tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg ha hpos.le)
    ((div_lt_one hpos).mpr hr)).const_mul M).const_mul A
  exact hf.not_ge (by simpa only [mul_zero] using ge_of_tendsto' hlim he)

end
end HeatKernel.FirstFoot.Weyl
