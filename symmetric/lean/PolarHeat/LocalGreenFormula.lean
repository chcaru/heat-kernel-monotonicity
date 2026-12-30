/-
Green's identity on an open coordinate domain when one factor is supported in a compact subset.
-/
import PolarHeat.CompactDivergence

open Filter Finset Real
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section
namespace Flux

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {g : E → Form E} {x : E} {f u : E → ℝ}

local notation "N" => Fin (Module.finrank ℝ E)
local notation "e" => stdOrthonormalBasis ℝ E

open MeasureTheory

theorem vanishes (h : u =ᶠ[𝓝 x] fun _ => 0) :
    bracket g u f x = 0 := by
  have hu : fderiv ℝ u x = 0 := by rw [h.fderiv_eq];simp
  change u x • current g f x - f x • (volumeFactor (g x) • (g x).inverse (fderiv ℝ u x)) = 0
  rw [h.self_of_nhds,hu,map_zero,smul_zero,smul_zero,zero_smul,sub_zero]

set_option maxHeartbeats 500000 in
theorem local_green [MeasurableSpace E] [BorelSpace E]
    {U S : Set E} (ho : IsOpen U) (hs : IsCompact S) (hl : S ⊆ U)
    (hp : ∀ y ∈ U, Positive (g y)) (hg : ContDiffOn ℝ ∞ g U)
    (h0 : ∀ y ∈ U, 0 < volumeFactor (g y))
    (hu : ContDiffOn ℝ 2 u U) (hf : ContDiffOn ℝ 2 f U)
    (hz : ∀ y ∈ U, y ∉ S → u y = 0) :
    (∫ y in U, volumeFactor (g y) * (u y * delta g f y - f y * delta g u y)
      ∂Measure.addHaar) = 0 := by
  let A := U.indicator (bracket g u f)
  have hin (y) (hy : y ∈ U) : A =ᶠ[𝓝 y] bracket g u f :=
    (ho.eventually_mem hy).mono fun _ h => Set.indicator_of_mem h _
  have hout (y) (hy : y ∉ S) : A y = 0 := by
    by_cases hm : y ∈ U
    · rw [(hin y hm).self_of_nhds]
      apply vanishes
      filter_upwards [ho.mem_nhds hm,hs.isClosed.isOpen_compl.mem_nhds hy] with z huh hsh
      exact hz z huh hsh
    exact Set.indicator_of_notMem hm _
  have outside (y) (hy : y ∉ U) : A =ᶠ[𝓝 y] fun _ => 0 :=
    (hs.isClosed.isOpen_compl.eventually_mem (show y ∈ Sᶜ from fun h => hy (hl h))).mono hout
  have pa (y) (hy : y ∈ U) : ∀ᶠ z in 𝓝 y, Positive (g z) := (ho.eventually_mem hy).mono hp
  have ha : ContDiff ℝ 1 A := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ U
    · have m := ho.mem_nhds hy
      exact (bracket_smooth (pa y hy) (hg.contDiffAt m) (h0 y hy) (hf.contDiffAt m)
        (hu.contDiffAt m)).congr_of_eventuallyEq (hin y hy)
    exact contDiffAt_const.congr_of_eventuallyEq (outside y hy)
  have hk := HasCompactSupport.of_support_subset_isCompact hs
    (Function.support_subset_iff'.mpr hout)
  rw [← integral_indicator ho.measurableSet,← integral_div ha hk]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ U
  · have m := ho.mem_nhds hy
    rw [Set.indicator_of_mem hy,← bracket_div (pa y hy) (hg.contDiffAt m) (h0 y hy)
      (hf.contDiffAt m) (hu.contDiffAt m),div,div,(hin y hy).fderiv_eq]
  rw [Set.indicator_of_notMem hy,div,(outside y hy).fderiv_eq]
  simp
end Flux
end
end PolarHeat.Geometry
