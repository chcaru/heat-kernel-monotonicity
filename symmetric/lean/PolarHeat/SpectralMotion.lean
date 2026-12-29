/-
Construction of the flat expansion for an actual heat-invariant translation family.
-/
import PolarHeat.TranslationAction
import PolarHeat.MetricTransfer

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

variable [MetricSpace X] [MeasurableSpace X] {μ : Measure X} [∀ i, FiniteDimensional ℂ (E i)]
    [FiniteDimensional ℝ V] {T : Translation X V} {a : X} {f : V → X} {L : Submodule ℤ V}
    {M : LocalFlats X L} {G : ℝ → V → ℝ}

namespace Resolution

structure Geometry (D : Resolution K E) (μ : Measure X) : Prop extends RealLevels D where
  dirichlet : ∀ i, Dirichlet μ (D.ev i) (D.rate i)

structure Symmetry (D : Resolution K E) (T : Translation X V) : Prop where
  add : T.Action
  smooth : ∀ i, T.Smooth (D.ev i)
  invariance : ∀ v t, 0 < t → ∀ y z, K t (T.move v y) (T.move v z) = K t y z

omit [FiniteDimensional ℝ V] in
lemma Geometry.motion (d : D.Geometry μ) (s : D.Symmetry T) (a : X) :
    D.Motion a (fun x => T.move x a) := by
  intro i
  obtain ⟨A,he,hf⟩ := (d.dirichlet i).orbit s.add (s.smooth i)
    (fun v => d.gram (s.invariance v) i)
  exact ⟨A,he,fun x => hf x a⟩

theorem Geometry.expansion (d : D.Geometry μ) (s : D.Symmetry T)
    (hm : (fun x => T.move x a) ∈ M.charts a)
    (hp : ∀ t, 0 < t → M.Profile (K t) (G t)) :
    ∃ B : Bands V ι, ∀ t, 0 < t → G t = B.spectrum.profile t := by
  obtain ⟨B,hB⟩ := D.bands (d.motion s a)
  refine ⟨B,fun t ht => funext fun x => ?_⟩
  exact ((hp t ht) a _ hm x).symm.trans (hB t ht x)

end Resolution

namespace Spectrum

variable (B : Spectrum V ι) (h : ∀ t, 0 < t → G t = B.profile t)
include h

theorem transport (p : ∀ t, 0 < t → Periodic L (G t)) :
    RegularKernel L G ∧ TwiceRegular L G := by
  have hp : ∀ t, 0 < t → Periodic L (B.profile t) := fun t ht => h t ht ▸ p t ht
  have ht (t : ℝ) (h' : 0 < t) : ContDiff ℝ 2 (G t) := by rw [h t h']; exact B.twice h'
  refine ⟨⟨p,fun t h' => (ht t h').of_le (by norm_num),?_⟩,⟨p,ht,?_⟩⟩
  · intro x v
    obtain ⟨j,H,hH⟩ := (B.regular hp).expansion x v
    exact ⟨j,H,fun t h' => by rw [h t h',hH t h']⟩
  intro x v w
  obtain ⟨j,H,hH⟩ := (B.twice_regular hp).mixed x v w
  exact ⟨j,H,fun t h' => by rw [h t h',hH t h']⟩

end Spectrum
end
end PolarHeat
