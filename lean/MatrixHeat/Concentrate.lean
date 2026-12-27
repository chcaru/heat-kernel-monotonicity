/-
A compactness argument for weak convergence. A single continuous
nonnegative function with vanishing expectation forces concentration
on its zero set. The conclusion permits Banach-valued tests.
-/
import FirstFoot.GeometricCriterion

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

open Turns Weyl
open Wronskians
open scoped Matrix.Norms.L2Operator
open MeasureTheory

variable {n : ℕ} {u : Vec n} {t : ℝ}

variable {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E]
    {S : Set X} {D : X → ℝ} {F : X → E} {L : E}

theorem compact_control (hs : IsCompact S) (hd : Continuous D) (hp : ∀ x ∈ S, 0 ≤ D x)
    (hf : Continuous F) (hz : ∀ x ∈ S, D x = 0 → F x = L) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S, ‖F x - L‖ ≤ ε + C * D x := by
  let A := S ∩ {x | ε ≤ ‖F x - L‖}
  have hc : Continuous (fun x => ‖F x - L‖) := (hf.sub continuous_const).norm
  have ha : IsCompact A := hs.inter_right (isClosed_le continuous_const hc)
  have hD (x) (hx : x ∈ A) : 0 < D x := by
    refine lt_of_le_of_ne (hp x hx.1) ?_
    intro h
    have hl : ε ≤ ‖F x - L‖ := hx.2
    rw [hz x hx.1 h.symm,sub_self,norm_zero] at hl
    exact he.not_ge hl
  obtain ⟨C,hC⟩ := ha.bddAbove_image (hc.continuousOn.div hd.continuousOn
    fun x hx => (hD x hx).ne')
  refine ⟨max C 0,le_max_right _ _,fun x hx => ?_⟩
  rcases le_total ε ‖F x - L‖ with hy|hy
  · have hm : ‖F x - L‖ / D x ≤ C := hC ⟨x,⟨hx,hy⟩,rfl⟩
    exact le_add_of_nonneg_of_le he.le ((div_le_iff₀ (hD x ⟨hx,hy⟩)).mp
      (hm.trans (le_max_left _ _)))
  exact le_add_of_le_of_nonneg hy (mul_nonneg (le_max_right _ _) (hp x hx))

variable [MeasurableSpace X] {μ : Measure X} [NormedSpace ℝ E] [CompleteSpace E]

theorem concentrate (hs : IsCompact S) (ha : ∀ᵐ x ∂μ, x ∈ S)
    (hd : Continuous D) (hp : ∀ x ∈ S, 0 ≤ D x)
    (hf : Continuous F) (hz : ∀ x ∈ S, D x = 0 → F x = L) {W : ℝ → X → ℝ}
    (hw : ∀ t, 0 < t → ∀ x, 0 ≤ W t x)
    (hi : ∀ t, 0 < t → Integrable (W t) μ ∧ Integrable (fun x => W t x * D x) μ ∧
      Integrable (fun x => W t x • F x) μ)
    (hm : ∀ t, 0 < t → (∫ x, W t x ∂μ) = 1)
    (hlim : Tendsto (fun t => ∫ x, W t x * D x ∂μ) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t => ∫ x, W t x • F x ∂μ) (𝓝[>] 0) (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨C,_,hc⟩ := compact_control hs hd hp hf hz (show 0 < ε/2 by positivity)
  have hl := (hlim.const_mul C).const_add (ε/2)
  rw [mul_zero,add_zero] at hl
  filter_upwards [self_mem_nhdsWithin,hl.eventually
    (gt_mem_nhds (half_lt_self he))] with t ht h
  obtain ⟨hi1,hi2,hi3⟩ := hi t ht
  have hi4 := hi1.smul_const L
  have hb : ‖∫ x, W t x • F x - W t x • L ∂μ‖ ≤
      ∫ x, (ε/2) * W t x + C * (W t x * D x) ∂μ := by
    apply norm_integral_le_of_norm_le ((hi1.const_mul _).add (hi2.const_mul _))
    filter_upwards [ha] with x hx
    rw [Pi.add_apply,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hw t ht x)]
    exact (mul_le_mul_of_nonneg_left (hc x hx) (hw t ht x)).trans_eq (by ring)
  rw [integral_sub hi3 hi4,integral_smul_const,hm t ht,one_smul,
    integral_add (hi1.const_mul _) (hi2.const_mul _),integral_const_mul,
    integral_const_mul,hm t ht,mul_one] at hb
  rw [dist_eq_norm]
  exact hb.trans_lt h

end
end HeatKernel.FirstFoot.MatrixHeat
