/-
The logarithmic derivative of the corrected amplitude along u = u₀ − c/T.
-/
import ClassicalGroups.ColdMotion

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Cold
noncomputable section

open Wronskians ShortTime EdgeJets

variable {m n p q r : ℕ} {T x y D R c A : ℝ} {s : ℂ}

def totalB (p : ℕ) (T D : ℝ) := basis p D+remainderR p T D

theorem total_deriv (w : Bounds p T R A) (hD : D ∈ Metric.ball (foot (p+1)) R) :
    HasDerivAt (totalB p T) (deriv (basis p) D+deriv (remainderR p T) D) D :=
  (basis_diff p (w.nozero _ hD)).differentiableAt.hasDerivAt.fun_add
    (w.regular _ hD).differentiableAt.hasDerivAt

theorem total_floor (hp : 3 ≤ p+1) (hR : 0 < R) (c A : ℝ) :
    ∀ᶠ T in atTop, Bounds p T R A →
      basis p (foot (p+1))/2 ≤ totalB p T (offset (p+1) c T) := by
  have hb := basis_pos hp
  have ht := near (show 0 < p+1 by omega) c
  have hu := (basis_diff p (foot_sine hp).ne').continuousAt.tendsto.comp ht
  have ho : Tendsto (fun T : ℝ => A/T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [ht.eventually (Metric.ball_mem_nhds _ hR),
    hu.eventually (lt_mem_nhds (show 3*basis p (foot (p+1))/4 < _ by linarith)),
    ho.eventually (gt_mem_nhds (show 0 < basis p (foot (p+1))/4 by linarith))]
    with T hd h₁ h₂
  intro h
  simp only [Function.comp_apply] at h₁
  rw [totalB]
  linarith [(abs_le.mp (h.size _ hd).1).1]

theorem quotient (hp : 3 ≤ p+1) (hc : 0 < c) (hR : 0 < R) (hA : 0 < A) :
    ∃ C > (0:ℝ), ∀ᶠ T in atTop, Bounds p T R A →
      let D := offset (p+1) c T
      0 < totalB p T D ∧ |deriv (totalB p T) D/totalB p T D+beta p| ≤ C/T := by
  obtain ⟨L,hL,h⟩ := motion hp hc
  have hb := basis_pos hp
  have ht := near (show 0 < p+1 by omega) c
  have he := beta_pos hp
  refine ⟨(L+A+beta p*A)/(basis p (foot (p+1))/2),by positivity,?_⟩
  filter_upwards [ht.eventually (Metric.ball_mem_nhds _ hR),h,total_floor hp hR c A]
    with T hd hl hf
  intro w D
  have hi := hf w
  have hu : 0 < totalB p T D := (by positivity : 0 < basis p (foot (p+1))/2).trans_le hi
  have hT := w.positive
  refine ⟨hu,?_⟩
  rw [div_add' _ _ _ hu.ne',abs_div,abs_of_pos hu,div_right_comm _ (_/2)]
  apply div_le_div₀ (by positivity) _ (by positivity) hi
  rw [(total_deriv w hd).deriv,totalB,abs_le]
  have hs := w.size D hd
  have hj := abs_le.mp hs.1
  have hk := abs_le.mp hs.2
  change |residual p D| ≤ _ at hl
  rw [residual,abs_le] at hl
  rw [add_div,add_div,mul_div_assoc]
  constructor <;> linarith only [hl.1,hl.2,hk.1,hk.2,
    mul_le_mul_of_nonneg_left hj.1 he.le,mul_le_mul_of_nonneg_left hj.2 he.le]
end
end HeatKernel.FirstFoot.Cold
