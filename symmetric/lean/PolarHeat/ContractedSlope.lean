/-
The derivative of every normalized face coefficient from the contracted interior derivative.
-/
import PolarHeat.NormalSlopeLimit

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
variable {c : ℝ}

variable [FiniteDimensional ℝ V] {v : ℝ} (h : StarFlow R G) (e : Line R q d)
include h e

theorem contracted_slope (hc : 0 < c)
    (ha : Expansion (fun t s => scaledFace R G q d t s / (c * amp R (q+s • d))) (fun _ => 1) b)
    (hv : Tendsto (fun a : ℝ => D d (correction R G) (a • q)) (𝓝[<] (1:ℝ)) (𝓝 v)) :
    deriv b 0 = v - shift R q d := by
  obtain ⟨c',b',hc',ha',ht⟩ := formula h e
  rw [(unique_expansion hc hc' ha ha').2.deriv_eq]
  have he : Tendsto (fun ε : ℝ => 1-ε) (𝓝[>] (0:ℝ)) (𝓝[<] (1:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [ContinuousWithinAt,Pi.sub_apply,sub_zero] using! (continuous_const.sub continuous_id :
        Continuous (fun ε : ℝ => 1-ε)).continuousWithinAt (x := 0) (s := Set.Ioi 0)
    exact eventually_mem_nhdsWithin.mono fun ε hp => sub_lt_self 1 (show 0 < ε from hp)
  have hl := (((he.mono_right nhdsWithin_le_nhds).mul (hv.comp he))).sub_const (shift R q d)
  rw [one_mul] at hl
  apply tendsto_nhds_unique ht (hl.congr' ?_)
  filter_upwards [he.eventually (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)),
    he.eventually self_mem_nhdsWithin] with ε hp hq
  rw [contraction h e hp hq]
  rfl

end
end PolarHeat.Stratum
