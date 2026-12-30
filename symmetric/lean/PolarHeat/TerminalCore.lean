/-
The contracted integral on the central neighborhood has the full C¹ expansion.
-/
import PolarHeat.TerminalRescaling
import PolarHeat.FaceTimeIntegral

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

def core (ε : ℝ) (b : ℝ × V → ℝ) (t s : ℝ) :=
  ∫ x, m.mainTerm t (ε*t) s x * b (s,x-center q d ε s)

include j in
lemma core_eq (he : 0 < ε) (hl : ε < 1) (ht : 0 < t) (b : ℝ × V → ℝ) (s : ℝ) :
    m.core ε b t s =
      constant R G q ε * localized R q (ε*(1-ε)) b (m.localPart ε) t s := by
  have hw : 0 < ε*(1-ε)*t := mul_pos (mul_pos he (sub_pos.mpr hl)) ht
  unfold core localized convolve average
  rw [translate_scale _ (center q d ε s) (sqrt_pos.mpr hw),← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  dsimp only
  rw [add_sub_cancel_left,← mul_assoc,m.main_scale j he hl ht s z]
  ring

def first (j : InteriorAt R ((1-ε) • q) G) (s : ℝ) :=
  constant R G q ε * (ε*(1-ε)/2 * trace2 R q (m.principal j) s +
    μ0 R q * m.linear j (s,0))

def zeroTerm (j : InteriorAt R ((1-ε) • q) G) (s : ℝ) :=
  constant R G q ε * (μ0 R q * m.principal j (s,0))

theorem core_expansion (he : 0 < ε) (hl : ε < 1) (hk : m.χ =ᶠ[𝓝 ((-ε) • q)] fun _ => 1) :
    ∃ b : ContDiffBump (0:ℝ × V),
    Expansion (m.core ε b) (m.zeroTerm j) (m.first j) := by
  obtain ⟨b,hb⟩ := (m.local_series j he hl hk).integrate R q (mul_pos he (sub_pos.mpr hl))
  refine ⟨b,(hb.const_mul (constant R G q ε)).congr ?_ EventuallyEq.rfl EventuallyEq.rfl⟩
  filter_upwards [atStart_pos] with p hp
  exact m.core_eq j he hl hp _ _
end LocalData
end
end PolarHeat.Stratum
