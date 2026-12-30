/-
Nonvanishing on a perpendicular edge including a first-order cancellation.
-/
import PolarHeat.StratumDerivative
import PolarHeat.StarFlow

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

variable [FiniteDimensional ℝ V] (h : StarFlow R G) (e : Line R q d)
include h e

lemma contraction {a : ℝ} (ha : 0 < a) (hb : a < 1) :
    deriv (fun s : ℝ => correction R G (a • (q+s • d))) 0 =
      a * D d (correction R G) (a • q) := by
  have hf := ((h.transport.smooth _ (e.interior ha hb)).differentiableAt one_ne_zero).hasFDerivAt
  have he : HasDerivAt (fun s : ℝ => a • (q+s • d)) (a • d) 0 := by
    simpa only [one_smul,smul_eq_mul] using! (((hasDerivAt_id' (0:ℝ)).smul_const d).const_add q).const_smul a
  simpa only [D,Function.comp_def,map_smul,smul_eq_mul] using!
    (hf.comp_hasDerivAt_of_eq 0 he (by simp)).deriv

theorem Formula.early (j : Formula R G q d) (ho : ⟪q,d⟫ = 0)
    (hn : ampSlope R q d ≠ 0 ∨
      ∃ v : ℝ, v ≠ shift R q d ∧ Tendsto
        (fun a : ℝ => D d (correction R G) (a • q)) (𝓝[<] (1:ℝ)) (𝓝 v)) :
    Early G q d := by
  obtain ⟨c,b,hc,ha,ht⟩ := j
  have hk : ampSlope R q d ≠ 0 ∨ deriv b 0 ≠ 0 := by
    refine hn.imp_right ?_
    rintro ⟨v,hv,hv'⟩
    have he : Tendsto (fun ε : ℝ => 1-ε) (𝓝[>] (0:ℝ)) (𝓝[<] (1:ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · simpa only [ContinuousWithinAt,Pi.sub_apply,sub_zero] using! (continuous_const.sub continuous_id :
          Continuous (fun ε : ℝ => 1-ε)).continuousWithinAt (x := 0) (s := Set.Ioi 0)
      exact eventually_mem_nhdsWithin.mono fun ε hp => sub_lt_self 1 (show 0 < ε from hp)
    have hl := (((he.mono_right nhdsWithin_le_nhds).mul (hv'.comp he))).sub_const (shift R q d)
    rw [one_mul] at hl
    have hh : deriv b 0 = v - shift R q d := by
      apply tendsto_nhds_unique ht (hl.congr' ?_)
      filter_upwards [he.eventually (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)),
        he.eventually self_mem_nhdsWithin] with ε hp hq
      rw [contraction h e hp hq];rfl
    exact hh.symm ▸ sub_ne_zero.mpr hv
  filter_upwards [ha.nonzero hk,self_mem_nhdsWithin] with t ht hp
  intro hz
  exact ht (normal_derivative e ho ((h.regular hp).differentiable (by simp) _) hz hc)
end
end PolarHeat.Stratum
