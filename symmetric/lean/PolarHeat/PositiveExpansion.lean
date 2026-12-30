/-
A positive leading term bounds the scaled function away from zero jointly in time and the line parameter.
-/
import PolarHeat.FaceMultiplication

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Riemann Geometry
open scoped ContDiff
variable {G : ℝ → V → ℝ} {p b : ℝ → ℝ} {f g : ℝ → ℝ → ℝ}

theorem Expansion.lower (h : Expansion f p b) (hp : 0 < p 0) :
    ∀ᶠ z in atStart (0:ℝ), p 0 / 2 < f z.1 z.2 := by
  obtain ⟨ha,hb,C,hC,he⟩ := h
  have ht : Tendsto (@Prod.fst ℝ ℝ) (atStart 0) (𝓝 0) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  have hh := ((ha.continuousAt.tendsto.comp tendsto_snd).add
    (ht.mul (hb.continuousAt.tendsto.comp tendsto_snd))).sub ((ht.pow 2).const_mul C)
  simp only [zero_mul,add_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at hh
  filter_upwards [he,hh.eventually (lt_mem_nhds (half_lt_self hp))] with z hz hu
  simp only [Function.comp_apply] at hu
  linarith [(abs_le.mp hz.2.1).1]

theorem Expansion.difference (h : Expansion f p b) (k : Expansion g p b) :
    Expansion (fun t s => f t s - g t s) (fun _ => 0) (fun _ => 0) := by
  simpa only [neg_one_mul,sub_eq_add_neg,add_neg_cancel] using! h.add (k.const_mul (-1))

end
end PolarHeat.Stratum
