/-
Two successive limits. All small times are tested, with the cutoff time fraction fixed before passing to the limit.
-/
import PolarHeat.TerminalControl

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Face
noncomputable section




/-- Six scalar integrals for the Gaussian test, before taking either limit. -/
structure Readout where
  I : ℝ → ℝ
  J : ℝ → ℝ
  correction : ℝ
  tangent : ℝ
  second : ℝ

structure Estimates (d : Readout) (t ε τ a b L C : ℝ) : Prop where
  flow : Flow d.I d.J (ε*t) C
  correction : |d.correction| ≤ C*d.I (ε*t)
  tangent : d.tangent = 2*(ε*t)*(d.J (ε*t)-d.correction)
  second : d.second ≤ C*(ε*t)*d.I (ε*t)
  residual : |d.J (ε*t)-(L+τ*a)*d.I (ε*t)-b*d.tangent| ≤
      C*(ε*τ*d.I (ε*t)+d.second)

variable {G : ℝ → ℝ} {a τ : ℝ → ℝ} {A L C : ℝ}

lemma extract_limit (ha : Tendsto a (𝓝[>] (0:ℝ)) (𝓝 A))
    (hτ : ∀ᶠ t in 𝓝[>] (0:ℝ),t ≤ τ t)
    (hc : 0 ≤ C)
    (he : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ b : ℝ, |b| ≤ C ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), G t = 0 → ∃ d : Readout,
        Estimates d t ε (τ t) (a ε) b L C ∧ d.J 0 = L*d.I 0)
    (hne : A ≠ 0) : ∀ᶠ t in 𝓝[>] (0:ℝ), G t ≠ 0 := by
  have hv : Tendsto (fun ε => price C L * ε) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using! (tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_const.mul continuous_id : Continuous (fun ε => price C L*ε)).tendsto 0)
        (s := Set.Ioi 0))
  obtain ⟨ε,⟨b,hb,hb'⟩,hp,hl⟩ :=
    (he.and ((show ∀ᶠ ε in 𝓝[>] (0:ℝ),0 < ε from self_mem_nhdsWithin).and (hv.eventually_lt ha.abs (abs_pos.mpr hne)))).exists
  have he' : 0 < ε := hp
  have hs : Tendsto (fun t => ε*t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using! (tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_const.mul continuous_id : Continuous (fun t => ε*t)).tendsto 0) (s := Set.Ioi 0))
  have hs' : Tendsto (fun t => C*(ε*t)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using! hs.const_mul C
  filter_upwards [hτ,self_mem_nhdsWithin,hb',hs.eventually (gt_mem_nhds zero_lt_one),
    hs'.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/6))] with t ht ht' hh hu hm
  intro hz
  obtain ⟨d,h,hd⟩ := hh hz
  have ht'' : 0 < t := ht'
  have h₀ := (mul_pos he' ht'').le
  obtain ⟨hi,hj⟩ := h.flow.ratio h₀ hc hm.le hd
  exact hl.not_ge (extract hi h₀ hu.le hc (ht''.trans_le ht)
    (mul_le_mul_of_nonneg_left ht he'.le) hb hj h.correction h.tangent h.second h.residual)
end
end PolarHeat.Face
