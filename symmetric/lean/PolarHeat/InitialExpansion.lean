/-
Transfer both terminal coefficients to the original face including the full differentiated remainder.
-/
import PolarHeat.ExteriorIntegral
import PolarHeat.TerminalCore
import PolarHeat.MovingTransfer

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Geometry Riemann Module MeasureTheory
open scoped ContDiff
variable {a v : V} {s u : ℝ} {f : V → ℝ} {F H : ℝ × V → ℝ}

variable [FiniteDimensional ℝ V] {g : V → ℝ} {G : ℝ → V → ℝ}

open Metric
variable [MeasurableSpace V] [BorelSpace V]

namespace LocalData
variable (m : LocalData R G q d)

variable {ε r : ℝ} (j : InteriorAt R ((1-ε) • q) G)

lemma terminal_split (he : 0 < ε) (hl : ε < 1) (ht : 0 < t) (s : ℝ)
    (b : ContDiffBump (0:ℝ × V)) :
    m.terminal ε t s = m.core ε b t s + m.exterior ε b t s := by
  have hu := mul_pos he ht
  have hk := mul_lt_of_lt_one_left ht hl
  have hw := (weight_lip R q (incident R q)).continuous
  have hf := (compact_param (A := m.farField ε b t) (t := s)
    hw m.cut.compact (m.rem_zero ε b t)
    (Eventually.of_forall fun _ _ => (m.rem_reg hl ht b.contDiff).contDiffAt.of_le (by decide))).1
  have hi : Integrable (m.mainTerm t (ε*t) s) := (m.I_regular hu hk s).1.const_mul _
  have heq : (fun x => m.mainTerm t (ε*t) s x * b (s,x-center q d ε s)) =
      m.mainTerm t (ε*t) s - (fun x => W R q x * m.farField ε b t s x) := by
    funext x
    simp only [Pi.sub_apply,m.mainTerm_eq,m.rem_eq,farAmp]
    ring
  rw [core,heq,integral_sub' hi hf,exterior,sub_add_cancel]
  exact (integral_const_mul _ _).symm

theorem terminal_expansion (he : 0 < ε) (hl : ε < 1)
    (hk : m.χ =ᶠ[𝓝 ((-ε) • q)] fun _ => 1) :
    Expansion (m.terminal ε) (m.zeroTerm j) (m.first j) := by
  obtain ⟨b,hb⟩ := m.core_expansion j he hl hk
  refine (hb.add (m.exterior_expansion he hl b)).congr ?_ ?_ ?_
  · filter_upwards [atStart_pos] with p hp
    exact m.terminal_split he hl hp _ _
  · simp
  simp

omit [MeasurableSpace V] [BorelSpace V] in
lemma small_center :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), m.χ =ᶠ[𝓝 ((-ε) • q)] (fun _ => 1) ∧
      m.a.h =ᶠ[𝓝 ((-ε) • q)] fun z => exp (logWall R q z) := by
  have hh : Tendsto (fun ε : ℝ => (-ε) • q) (𝓝[>] 0) (𝓝 0) := by
    simpa using! (show Continuous (fun ε : ℝ => (-ε) • q) by fun_prop).continuousWithinAt
      (x := 0) (s := Set.Ioi 0) |>.tendsto
  exact hh.eventually (m.cut.near.eventuallyEq_nhds.and m.a.germ.eventuallyEq_nhds)

theorem initial_expansion :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ j : InteriorAt R ((1-ε) • q) G,
      Expansion m.initial (m.zeroTerm j) (m.first j) := by
  filter_upwards [m.transfer_expansion,m.small_center,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with ε hh hk he hl j
  exact hh _ _ (m.terminal_expansion j he hl hk.1)
end LocalData
end
end PolarHeat.Stratum
