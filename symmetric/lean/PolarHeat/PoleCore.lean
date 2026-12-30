/-
One fixed normal ball controls the support and all moving-pole amplitudes.
-/
import PolarHeat.PoleCollar
import PolarHeat.ParametricDefect

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {f u : X → ℝ} {p x : X} {z : E}
open Geometry

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
open Metric
variable {G : E → E → Form E} {F : E → E → X} {Z : E × E → E} {r d : ℝ}

namespace Moving
variable {χ : E → ℝ} {S : Set E} {a : E} {y : X} {t : ℝ} {n m : ℕ}

namespace Patch

variable (b : Patch x G F Z r d χ S)
variable [FiniteDimensional ℝ E]
variable [IsManifold 𝓘(ℝ,E) ∞ X] {v : E}
open Pole
include b

def core (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (r d : ℝ) :=
  ball (0:E) r ∩ ball 0 (d/4)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] in
lemma core_support : tsupport χ ⊆ core E r d := fun _ hz => ⟨b.support hz,b.close hz⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] in
lemma core_near (ha : a ∈ S) (hz : z ∈ core E r d) :
    F a z ∈ ball x d ∧ Z (a,chartAt E x (F a z)) = z := by
  have hi : F a z ∈ ball x d := by
    have h1 := hz.2
    rw [mem_ball,dist_zero_right] at h1
    rw [mem_ball]
    linarith [b.moving.small,b.small a ha,(b.window a ha).distance z hz.1,
      dist_triangle (F a z) (F a 0) x]
  obtain ⟨hv,he,_⟩ := b.log a ha _ hi
  exact ⟨hi,(b.window a ha).one hv hz.1 he⟩

omit [FiniteDimensional ℝ E] in
lemma core_regular (ha : a ∈ S) {A : ℝ × E × E → ℝ} (h : ContDiff ℝ ∞ A)
    (s : ℝ) (u : E) (hu : u ∈ core E r d) :
    ContDiffAt ℝ ∞ (Function.uncurry (fun t z => A (t,a,chartAt E x (F a z)))) (s,u) := by
  have hp := (b.log a ha _ (b.core_near ha hu).1).2.2
  have ho := (chartAt E x).open_source.mem_nhds hp
  have hh : ContDiffAt ℝ ∞ (chartAt E x ∘ F a) u :=
    contMDiffAt_iff_contDiffAt.mp ((contMDiffOn_chart.contMDiffAt ho).comp u
      ((b.window a ha).smooth u))
  exact h.contDiffAt.comp _ (contDiffAt_fst.prodMk
    (contDiffAt_const.prodMk (hh.comp (f := @Prod.snd ℝ E) (s,u) contDiffAt_snd)))
end Patch
end Moving
end
end PolarHeat.Riemann
