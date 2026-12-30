/-
Time powers remaining after removal of the Gaussian.
-/
import PolarHeat.ReversePulse

open Filter Metric Real
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open Geometry

variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    {G V F : ℝ → D → ℝ} {d t : ℝ} {b : ℕ} {x : D}

abbrev startFilter (D : Type) [NormedAddCommGroup D] : Filter (ℝ × D) :=
  (𝓝[>] (0:ℝ)) ×ˢ 𝓝 (0:D)

omit [InnerProductSpace ℝ D] in
lemma start_pos : ∀ᶠ p in startFilter D, 0 < p.1 := tendsto_fst.eventually self_mem_nhdsWithin

omit [InnerProductSpace ℝ D] in
lemma start_zero : Tendsto (@id (ℝ × D)) (startFilter D) (𝓝 (0,0)) :=
  (tendsto_fst.mono_right nhdsWithin_le_nhds).prodMk_nhds tendsto_snd

lemma start_linear (u : D) : Tendsto (fun p : ℝ × D => ⟪p.2,u⟫/2) (startFilter D) (𝓝 0) := by
  have hh : Continuous (fun p : ℝ × D => ⟪p.2,u⟫/2) := by fun_prop
  simpa using! (hh.tendsto (0,0)).comp start_zero

lemma pulse_vanish {P : ℝ × D → ℝ} (h : ∀ᶠ p in startFilter D,
    |P p| ≤ p.1^b * pulse d p.1 p.2) {l : ℕ} (hl : l < b) :
    Tendsto (fun p => P p * reversePulse d p.1 p.2 / p.1^l) (startFilter D) (𝓝 0) := by
  have hh : Tendsto (fun p : ℝ × D => p.1^(b-l)) (startFilter D) (𝓝 0) := by
    simpa only [zero_pow (Nat.sub_pos_of_lt hl).ne'] using!
      (show Tendsto (@Prod.fst ℝ D) (startFilter D) (𝓝 0) from
        tendsto_fst.mono_right nhdsWithin_le_nhds).pow (b-l)
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [start_pos,h] with p hp hv
  have hp' := reversePulse_pos d hp p.2
  simp only [Function.comp_apply,abs_div,abs_mul,abs_of_pos hp',abs_of_pos (pow_pos hp l)]
  rw [div_le_iff₀ (pow_pos hp _),pow_sub_mul_pow _ hl.le]
  exact (mul_le_mul_of_nonneg_right hv hp'.le).trans_eq
    (by rw [mul_assoc,reversePulse_mul d hp,mul_one])

def scaled (d : ℝ) (V : ℝ → D → ℝ) (t : ℝ) (x : D) := V t x * reversePulse d t x

lemma pulse_simple {P : ℝ × D → ℝ} (h : ∀ᶠ p in startFilter D,
    |P p| ≤ p.1^b * pulse d p.1 p.2) (hb : 0 < b) :
    Tendsto (fun p => P p * reversePulse d p.1 p.2) (startFilter D) (𝓝 0) := by
  simpa using pulse_vanish h hb
end
end PolarHeat.Riemann
