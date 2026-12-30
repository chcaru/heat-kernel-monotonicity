/-
Decay after division by a chosen power of time and by the Gaussian, near any fixed point.
-/
import PolarHeat.PulseDecay
import PolarHeat.OffExpansion

open Filter Metric Real
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open Geometry

variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    {G V F : ℝ → D → ℝ} {d t : ℝ} {b : ℕ} {x : D}

abbrev atStart (x : D) : Filter (ℝ × D) := (𝓝[>] (0:ℝ)) ×ˢ 𝓝 x

omit [InnerProductSpace ℝ D] in
lemma atStart_pos : ∀ᶠ p in atStart x, 0 < p.1 := tendsto_fst.eventually self_mem_nhdsWithin

omit [InnerProductSpace ℝ D] in
lemma atStart_zero : Tendsto (@id (ℝ × D)) (atStart x) (𝓝 (0,x)) :=
  (tendsto_fst.mono_right nhdsWithin_le_nhds).prodMk_nhds tendsto_snd

omit [InnerProductSpace ℝ D] in
lemma atStart_fix (x : D) : Tendsto (fun t => (t,x)) (𝓝[>] (0:ℝ)) (atStart x) :=
  tendsto_id.prodMk tendsto_const_nhds

lemma atStart_linear (x u : D) :
    Tendsto (fun p : ℝ × D => ⟪p.2,u⟫/2) (atStart x) (𝓝 (⟪x,u⟫/2)) := by
  have hh : Continuous (fun p : ℝ × D => ⟪p.2,u⟫/2) := by fun_prop
  exact (hh.tendsto (0,x)).comp atStart_zero

lemma pulse_decay {P : ℝ × D → ℝ} (h : ∀ᶠ p in atStart x,
    |P p| ≤ p.1^b * pulse d p.1 p.2) {l : ℕ} (hl : l < b) :
    Tendsto (fun p => P p * reversePulse d p.1 p.2 / p.1^l) (atStart x) (𝓝 0) := by
  have hh : Tendsto (fun p : ℝ × D => p.1^(b-l)) (atStart x) (𝓝 0) := by
    simpa only [zero_pow (Nat.sub_pos_of_lt hl).ne'] using!
      (show Tendsto (@Prod.fst ℝ D) (atStart x) (𝓝 0) from
        tendsto_fst.mono_right nhdsWithin_le_nhds).pow (b-l)
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [atStart_pos,h] with p hp hv
  have hp' := reversePulse_pos d hp p.2
  simp only [Function.comp_apply,abs_div,abs_mul,abs_of_pos hp',abs_of_pos (pow_pos hp l)]
  rw [div_le_iff₀ (pow_pos hp _),pow_sub_mul_pow _ hl.le]
  exact (mul_le_mul_of_nonneg_right hv hp'.le).trans_eq
    (by rw [mul_assoc,reversePulse_mul d hp,mul_one])

end
end PolarHeat.Riemann
