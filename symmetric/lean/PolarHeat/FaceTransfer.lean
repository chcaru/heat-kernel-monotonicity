/-
Uniform bounds for a short backwards integral with a relative error term.
-/
import PolarHeat.MoveParameter
import PolarHeat.FaceRemainders

open Filter Real Set
open scoped Topology ContDiff

namespace PolarHeat.Stratum
noncomputable section

open Riemann

variable {a b c u s t C M L T : ℝ} {p q : ℝ → ℝ}

variable {f g : ℝ → ℝ → ℝ}

/-- An integration interval of length at most t and its time residual.
All bounds are taken after applying the final normalizing factor. -/
structure Transfer (f g : ℝ → ℝ → ℝ) where
  I : ℝ → ℝ → ℝ → ℝ
  J : ℝ → ℝ → ℝ → ℝ
  duration : ℝ → ℝ
  C : ℝ
  positive : 0 < C
  time : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < duration t ∧ duration t ≤ t
  law : ∀ᶠ z in atStart (0:ℝ),
    let t := z.1
    let x := z.2
    ContDiffAt ℝ 1 (f t) x ∧ I t 0 x = f t x ∧ I t (duration t) x = g t x ∧
    ContinuousOn (fun u => I t u x) (Icc 0 (duration t)) ∧
    ∀ u ∈ Ioo 0 (duration t), HasDerivAt (fun v => I t v x) (J t u x) u ∧
      |J t u x| ≤ C * t * (|I t u x| + 1) ∧ DifferentiableAt ℝ (J t u) x ∧
      |deriv (J t u) x| ≤ C * t * (|I t u x| + 1)

namespace Transfer
variable (h : Transfer f g) (e : Expansion g p q)
include h e

lemma uniform :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ z in atStart (0:ℝ),
      let t := z.1
      let x := z.2
      ContinuousOn (fun u => h.I t u x) (Icc 0 (h.duration t)) ∧
      ∀ u ∈ Ioo 0 (h.duration t), HasDerivAt (fun v => h.I t v x) (h.J t u x) u ∧
        |h.J t u x| ≤ A * t ∧ DifferentiableAt ℝ (h.J t u) x ∧
        |deriv (h.J t u) x| ≤ A * t := by
  obtain ⟨M,hM,hm⟩ := e.bounded
  have hc := h.positive
  refine ⟨h.C*(2*M+2),by positivity,?_⟩
  have ht : Tendsto (@Prod.fst ℝ ℝ) (atStart 0) (𝓝 0) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  have hs := (ht.const_mul h.C).mul ht
  rw [mul_zero] at hs
  filter_upwards [h.law,tendsto_fst.eventually h.time,hm,
    hs.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with z hz hu hv hh
  obtain ⟨_,_,he,hct,hd⟩ := hz
  have hp : 0 < h.C*z.1 := mul_pos hc (hu.1.trans_le hu.2)
  rw [← he] at hv
  have hi := absorb_terminal hu.1.le hct (fun _ hx => (hd _ hx).1)
    (fun _ hx => (hd _ hx).2.1) hp.le ((mul_le_mul_of_nonneg_left hu.2 hp.le).trans hh) hv
  refine ⟨hct,fun u hx => ?_⟩
  have hb : h.C * z.1 * (|h.I z.1 u z.2| + 1) ≤ h.C * (2*M+2) * z.1 := by
    rw [mul_right_comm h.C (2*M+2)]
    exact mul_le_mul_of_nonneg_left (by linarith [hi u (Ioo_subset_Icc_self hx)]) hp.le
  have k := hd u hx
  exact ⟨k.1,k.2.1.trans hb,k.2.2.1,k.2.2.2.trans hb⟩
end Transfer
end
end PolarHeat.Stratum
