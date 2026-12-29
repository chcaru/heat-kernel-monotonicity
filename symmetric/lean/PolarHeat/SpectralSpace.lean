/-
The common spectral and metric inputs. No regularity, sign or ray-order conclusion is assumed.
-/
import PolarHeat.DiagonalPeak
import PolarHeat.PolarOrder
import PolarHeat.TimeQuantifiers

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {ι : Type} {t u : ℝ} {x v w : V} {z : ℝ × V}

open MeasureTheory

variable {X : Type*} {K : ℝ → X → X → ℝ}
    {E : ι → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    {D : Resolution K E}

variable [MetricSpace X] [MeasurableSpace X] {μ : Measure X} {a : X}
    {T : Translation X V} {L : Submodule ℤ V} {M : LocalFlats X L} {G : ℝ → V → ℝ}

structure SpectralSpace (M : LocalFlats X L) (μ : Measure X) (K : ℝ → X → X → ℝ)
    (G : ℝ → V → ℝ) where
  level : Type
  fiber : level → Type
  [normed : ∀ i, NormedAddCommGroup (fiber i)]
  [hilbert : ∀ i, InnerProductSpace ℂ (fiber i)]
  [finite : ∀ i, FiniteDimensional ℂ (fiber i)]
  resolution : Resolution K fiber
  geometry : resolution.Geometry μ
  source : PointSource μ K
  translation : Translation X V
  symmetry : resolution.Symmetry translation
  pole : X
  axis : (fun x => translation.move x pole) ∈ M.charts pole
  profile : ∀ t, 0 < t → M.Profile (K t) (G t)

namespace SpectralSpace

attribute [local instance] normed hilbert finite

variable (P : SpectralSpace M μ K G)
include P

lemma central (ht : 0 < t) (x : V) : K t P.pole (P.translation.move x P.pole) = G t x :=
  P.profile t ht _ _ P.axis x

lemma peak (ht : 0 < t) (x : V) (hn : x ∉ L) : G t x < G t 0 := by
  have he : P.pole ≠ P.translation.move x P.pole := by
    intro e
    have hp : P.translation.move x P.pole = P.translation.move 0 P.pole :=
      e.symm.trans (P.translation.origin _).symm
    obtain ⟨z,hz,h⟩ := M.overlap _ _ P.axis _ P.axis x 0 hp
    rw [norm_zero,norm_eq_zero,sub_eq_zero] at h
    exact hn (h.symm ▸ hz)
  rw [← P.central ht,← P.central ht 0,P.translation.origin]
  exact P.source.peak P.resolution ht (P.symmetry.invariance x _ ht _ _) he

lemma periodic (t : ℝ) (ht : 0 < t) : Periodic L (G t) := by
  haveI : Nonempty X := ⟨P.pole⟩
  exact (P.profile _ ht).periodic

lemma times : timesOf K = good L G := by
  haveI : Nonempty X := ⟨P.pole⟩
  ext t
  exact and_congr_right fun ht => (P.profile _ ht).weak

variable [FiniteDimensional ℝ V]

lemma expansion : ∃ B : Bands V P.level, ∀ t, 0 < t → G t = B.spectrum.profile t :=
  P.geometry.expansion P.symmetry P.axis P.profile

theorem regular : RegularKernel L G ∧ TwiceRegular L G := by
  obtain ⟨B,hB⟩ := P.expansion
  exact B.spectrum.transport hB P.periodic

lemma analytic (ht : 0 < t) (x : V) :
    AnalyticOnNhd ℝ (fun u : ℝ => G t (u • x)) Set.univ := by
  obtain ⟨B,hB⟩ := P.expansion
  rw [hB t ht]
  exact B.positive.analytic ht x

theorem strict (ht : 0 < t) (h : Radial L (G t)) : StrictlyDecreases (K t) := by
  haveI : Nonempty X := ⟨P.pole⟩
  exact (P.profile _ ht).strict.mpr (PDE.strict_radial h (P.analytic ht) (P.peak ht))

theorem weak_iff_strict (ht : 0 < t) : Decreases (K t) ↔ StrictlyDecreases (K t) := by
  haveI : Nonempty X := ⟨P.pole⟩
  exact ⟨fun h => P.strict ht ((P.profile _ ht).weak.mp h), strict_weak⟩

end SpectralSpace
end
end PolarHeat
