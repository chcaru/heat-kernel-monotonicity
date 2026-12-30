/-
Moving expansions through errors that are quadratic with their first parameter derivative.
-/
import PolarHeat.StratumJet

open Filter Real Set
open scoped Topology ContDiff

namespace PolarHeat.Stratum
noncomputable section

open Riemann

variable {a b c u s t C M L T : ℝ} {p q : ℝ → ℝ}

variable {f g : ℝ → ℝ → ℝ}

/-- The bound only concerns a product neighborhood of time zero from
the right and the interior parameter value zero. -/
def Near (f g : ℝ → ℝ → ℝ) : Prop := ∃ C : ℝ, 0 < C ∧
  ∀ᶠ z in atStart (0:ℝ), ContDiffAt ℝ 1 (f z.1) z.2 ∧ ContDiffAt ℝ 1 (g z.1) z.2 ∧
    |f z.1 z.2 - g z.1 z.2| ≤ C * z.1^2 ∧
    |deriv (f z.1) z.2 - deriv (g z.1) z.2| ≤ C * z.1^2

lemma two_bounds {x y a b u v : ℝ} (h : |x-y| ≤ a*v) (k : |y-u| ≤ b*v) :
    |x-u| ≤ (a+b)*v := by
  rw [add_mul]
  exact (abs_sub_le x y u).trans (add_le_add h k)

lemma Near.symm (h : Near f g) : Near g f := by
  obtain ⟨C,hc,he⟩ := h
  refine ⟨C,hc,?_⟩
  filter_upwards [he] with z hz
  exact ⟨hz.2.1,hz.1,by rw [abs_sub_comm];exact hz.2.2.1,
    by rw [abs_sub_comm];exact hz.2.2.2⟩

lemma Near.trans {h : ℝ → ℝ → ℝ} (a : Near f g) (b : Near g h) : Near f h := by
  obtain ⟨C,hc,he⟩ := a
  obtain ⟨D,hd,hh⟩ := b
  refine ⟨C+D,add_pos hc hd,?_⟩
  filter_upwards [he,hh] with z hf hg
  exact ⟨hf.1,hg.2.1,two_bounds hf.2.2.1 hg.2.2.1,two_bounds hf.2.2.2 hg.2.2.2⟩

lemma Near.expansion (h : Near f g) (a : Expansion g p q) : Expansion f p q := by
  obtain ⟨C,hc,he⟩ := h
  obtain ⟨hp,hq,D,hd,ha⟩ := a
  refine ⟨hp,hq,C+D,add_pos hc hd,?_⟩
  filter_upwards [he,ha] with z hf hg
  refine ⟨hf.1,?_,?_⟩
  · rw [sub_sub]
    exact two_bounds hf.2.2.1 (by rw [← sub_sub];exact hg.2.1)
  rw [sub_sub]
  exact two_bounds hf.2.2.2 (by rw [← sub_sub];exact hg.2.2)

lemma Expansion.bounded (h : Expansion g p q) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ z in atStart (0:ℝ), |g z.1 z.2| ≤ M := by
  obtain ⟨hp,hq,C,hc,he⟩ := h
  have ht : Tendsto (@Prod.fst ℝ ℝ) (atStart 0) (𝓝 0) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  have hh := (((hp.continuousAt.tendsto.comp tendsto_snd).add
    (ht.mul (hq.continuousAt.tendsto.comp tendsto_snd))).abs).add ((ht.pow 2).const_mul C)
  simp only [zero_mul,add_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] at hh
  refine ⟨|p 0|+1,by positivity,?_⟩
  filter_upwards [he,hh.eventually (ge_mem_nhds (lt_add_one _))] with z hz hu
  have h' := hz.2.1
  rw [sub_sub] at h'
  simp only [Function.comp_apply] at hu
  linarith [abs_sub_abs_le_abs_sub (g z.1 z.2) (p z.2 + z.1 * q z.2)]
end
end PolarHeat.Stratum
