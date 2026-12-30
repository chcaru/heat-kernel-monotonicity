/-
Local equality, derivative bounds and the sum rule for uniform expansions.
-/
import PolarHeat.DifferentiatedTransfer

open Filter Real Set
open scoped Topology ContDiff

namespace PolarHeat.Stratum
noncomputable section

open Riemann

variable {a b c u s t C M L T : ℝ} {p q : ℝ → ℝ}

variable {f g : ℝ → ℝ → ℝ}

variable {p' q' : ℝ → ℝ}

lemma regular_near (hp : ContDiffAt ℝ ∞ p 0) :
    ∀ᶠ z in atStart (0:ℝ), ContDiffAt ℝ 1 p z.2 :=
  tendsto_snd.eventually ((hp.of_le (by decide : (1:WithTop ℕ∞) ≤ ∞)).eventually (by decide))

lemma regular_bounds (hp : ContDiffAt ℝ ∞ p 0) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ z in atStart (0:ℝ), |p z.2| ≤ M ∧ |deriv p z.2| ≤ M := by
  have hd : ContinuousAt (deriv p) 0 :=
    (hp.continuousAt_fderiv (by simp)).clm_apply (continuousAt_const (y := (1:ℝ)))
  refine ⟨|p 0|+|deriv p 0|+1,by positivity,?_⟩
  exact tendsto_snd.eventually ((hp.continuousAt.abs.eventually
    (ge_mem_nhds (by linarith [abs_nonneg (deriv p 0)]))).and
    (hd.abs.eventually (ge_mem_nhds (by linarith [abs_nonneg (p 0)]))))

lemma Expansion.congr (h : Expansion f p q)
    (he : ∀ᶠ z in atStart (0:ℝ), g z.1 z.2 = f z.1 z.2)
    (hp : p' =ᶠ[𝓝 0] p) (hq : q' =ᶠ[𝓝 0] q) : Expansion g p' q' := by
  obtain ⟨hx,hy,C,hC,hb⟩ := h
  refine ⟨hx.congr_of_eventuallyEq hp,hy.congr_of_eventuallyEq hq,C,hC,?_⟩
  filter_upwards [local_parameter he,hb,tendsto_snd.eventually hp.eventuallyEq_nhds,
    tendsto_snd.eventually hq.eventuallyEq_nhds] with z hg hf h₁ h₂
  have hz : g z.1 =ᶠ[𝓝 z.2] f z.1 := hg
  rw [hz.eq_of_nhds,h₁.eq_of_nhds,h₂.eq_of_nhds,hz.deriv_eq,h₁.deriv_eq,h₂.deriv_eq]
  exact ⟨hf.1.congr_of_eventuallyEq hz,hf.2⟩

lemma Expansion.add (h : Expansion f p q) (k : Expansion g p' q') :
    Expansion (fun t s => f t s + g t s) (fun s => p s + p' s) (fun s => q s + q' s) := by
  obtain ⟨ha,hb,C,hC,hf⟩ := h
  obtain ⟨hc,hd,A,hA,hg⟩ := k
  refine ⟨ha.add hc,hb.add hd,C+A,add_pos hC hA,?_⟩
  filter_upwards [hf,hg,regular_near ha,regular_near hb,regular_near hc,regular_near hd]
    with z x y ha hb hc hd
  rw [deriv_fun_add (x.1.differentiableAt one_ne_zero) (y.1.differentiableAt one_ne_zero),
    deriv_fun_add (ha.differentiableAt one_ne_zero) (hc.differentiableAt one_ne_zero),
    deriv_fun_add (hb.differentiableAt one_ne_zero) (hd.differentiableAt one_ne_zero),add_mul]
  refine ⟨x.1.add y.1,?_,?_⟩
  · convert! (abs_add_le ..).trans (add_le_add x.2.1 y.2.1) using 1
    congr 1
    ring
  convert! (abs_add_le ..).trans (add_le_add x.2.2 y.2.2) using 1
  congr 1
  ring
end
end PolarHeat.Stratum
