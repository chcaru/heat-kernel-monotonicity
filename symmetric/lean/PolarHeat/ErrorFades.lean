/-
Uniform decay of the forcing after spatial derivatives.
-/
import PolarHeat.ErrorDomination
import PolarHeat.UniformQuotient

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

theorem ErrorForm.fades (hf : ErrorForm U χ n j F) (hu : IsOpen U)
    (h : Normalized g) (c : Truncation χ) (hs : tsupport χ ⊆ U)
    {b : ℕ} (hn : j + b < n) (hd : halfDim E < b) : Fades F := by
  constructor
  · intro s ht y
    by_cases hy : y ∈ U
    · exact (hf.smooth hu ht hy).continuousAt
    apply (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq
    have hh := (isClosed_tsupport χ).isOpen_compl.mem_nhds (mt (@hs y) hy)
    filter_upwards [continuousAt_snd.eventually hh] with z hz using hf.1 z.1 z.2 hz
  obtain ⟨R,hR,hr⟩ := hf.dominates h c hs hn 0
  obtain ⟨C,hC,hc⟩ := c.size h 0
  let d := (b:ℝ) - halfDim E
  have hd' : 0 < d := sub_pos.mpr hd
  have he : Tendsto (fun t : ℝ => C * t^d) (𝓝[>] 0) (𝓝 0) := by
    have hh := ((Real.continuousAt_rpow_const 0 d (Or.inr hd'.le)).continuousWithinAt
      (s := Set.Ioi (0:ℝ))).tendsto.const_mul C
    simpa only [Real.zero_rpow hd'.ne',mul_zero] using hh
  have hh : Tendsto (fun t : ℝ => exp (-R/(4*t))) (𝓝[>] 0) (𝓝 0) := by
    simpa using gaussian_power hR 0
  intro ε hε
  filter_upwards [hr,hc,he.eventually (gt_mem_nhds hε),hh.eventually (gt_mem_nhds hε),
    self_mem_nhdsWithin] with t hb ht hl hv hp y
  change 0 < t at hp
  have hs' : exp (-(‖y‖^2)/(4*t)) ≤ 1 := exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have hb' : t^b * cutoff g χ 0 t y ≤ C * t^d := by
    refine (mul_le_mul_of_nonneg_left (ht y).2 (pow_nonneg hp.le b)).trans ?_
    rw [leader_eq,show d = (b:ℝ) + -halfDim E from rfl,rpow_add hp,rpow_natCast]
    calc
      _ ≤ t^b * (C * (t^(-halfDim E) * 1)) := by gcongr
      _ = _ := by ring
  linarith [hb y]
end
end PolarHeat.Geometry
