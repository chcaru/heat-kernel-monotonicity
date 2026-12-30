/-
Absorb the smooth high-order term uniformly on the cutoff support.
-/
import PolarHeat.ErrorForm

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {g : E → Form E} {x : E} {z : E × E}

variable {G : Form E} {ι : Type} [Fintype ι] {a : ι → E}
    {f u v : E → ℝ}

open Real Module

variable {t : ℝ}

variable {χ : E → ℝ} {n : ℕ}

variable {U : Set E} {A B F : ℝ → E → ℝ} {j : ℕ} {Z : E → E}

open Riemann

omit [FiniteDimensional ℝ E] in
lemma amplitude_bound (c : Truncation χ) (hs : tsupport χ ⊆ U)
    (ha : ∀ t, ∀ y ∈ U, ContDiffAt ℝ ∞ (Function.uncurry A) (t,y)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Ioo (0:ℝ) 1, ∀ y ∈ tsupport χ, |A t y| ≤ C := by
  have hc : ContinuousOn (Function.uncurry A)
      (Set.Icc (0:ℝ) 1 ×ˢ tsupport χ) :=
    fun p hp => (ha _ _ (hs hp.2)).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod
    (show IsCompact (tsupport χ) from c.compact)).exists_bound_of_continuousOn hc
  exact ⟨|C|,abs_nonneg _,fun t ht y hy =>
    (hC (t,y) ⟨⟨ht.1.le,ht.2.le⟩,hy⟩).trans (le_abs_self _)⟩

lemma amplitude_main (h : Normalized g) (c : Truncation χ) (hs : tsupport χ ⊆ U)
    (hb : ∀ t, ∀ y ∈ U, ContDiffAt ℝ ∞ (Function.uncurry B) (t,y))
    {b : ℕ} (hn : j + b < n) (l : ℕ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y ∈ tsupport χ,
      2 * t^n * |B t y| ≤ t^j * (t^b * approx g l t y) := by
  obtain ⟨C,_,hC⟩ := amplitude_bound c hs hb
  have hh : Continuous (fun z : ℝ × E => 2 * z.1^(n-(j+b)) * C) :=
    (continuous_const.mul (continuous_fst.pow _)).mul continuous_const
  have he := c.uniform hh (h.approx_smooth l).continuous (by
    intro y _
    simp [Function.uncurry,zero_pow (Nat.sub_pos_of_lt hn).ne',principal_pos])
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,Ioo_mem_nhdsGT one_pos] with t ha ht y hy
  have hp := ht.1
  have hv := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (hC t ht y hy)
      (by positivity : 0 ≤ 2 * t^(n-(j+b)))).trans (ha y hy).le)
    (pow_nonneg hp.le (j+b))
  rw [show t^n = t^(n-(j+b)) * t^(j+b) from
    (pow_sub_mul_pow t hn.le).symm]
  rw [pow_add] at hv ⊢
  simp only [Function.uncurry] at hv
  linarith only [hv]
end
end PolarHeat.Geometry
