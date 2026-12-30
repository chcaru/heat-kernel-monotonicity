/-
A C¹ expansion determines a unique coefficient on a neighborhood of the foot.
-/
import PolarHeat.StratumFormula
import PolarHeat.OffPulseDecay

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open ClassicalType Riemann Face
open scoped ContDiff

variable {G : ℝ → V → ℝ} {p b : ℝ → ℝ} {f g : ℝ → ℝ → ℝ}

lemma first_ratio {u : ℝ → ℝ} {a b C : ℝ}
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), |u t - a - t*b| ≤ C * t^2) :
    Tendsto (fun t => (u t - a) / t) (𝓝[>] (0:ℝ)) (𝓝 b) := by
  have ht : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hh := ht.const_mul C
  rw [mul_zero] at hh
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hh
  filter_upwards [self_mem_nhdsWithin,h] with t hp he
  have ht : 0 < t := hp
  simp only [Real.norm_eq_abs,id]
  rw [div_sub' ht.ne',abs_div,abs_of_pos ht,div_le_iff₀ ht]
  rwa [mul_assoc,← sq]

lemma Expansion.at_zero (h : Expansion f p b) :
    ∀ᶠ s in 𝓝 (0:ℝ),
      Tendsto (fun t => (f t s - p s) / t) (𝓝[>] (0:ℝ)) (𝓝 (b s)) ∧
      Tendsto (fun t => (deriv (f t) s - deriv p s) / t)
        (𝓝[>] (0:ℝ)) (𝓝 (deriv b s)) := by
  obtain ⟨_,_,C,_,he⟩ := h
  obtain ⟨pt,ht,ps,hs,h⟩ := eventually_prod_iff.mp he
  exact hs.mono fun s h' => ⟨first_ratio (ht.mono (fun _ h₁ => (h h₁ h').2.1)),
    first_ratio (ht.mono (fun _ h₁ => (h h₁ h').2.2))⟩

lemma Expansion.unique {c : ℝ → ℝ} (h : Expansion f p b) (k : Expansion f p c) :
    deriv b 0 = deriv c 0 := by
  exact Filter.EventuallyEq.deriv_eq (show b =ᶠ[𝓝 0] c from
    (h.at_zero.and k.at_zero).mono fun _ ⟨a,d⟩ => tendsto_nhds_unique a.1 d.1)
end
end PolarHeat.Stratum
