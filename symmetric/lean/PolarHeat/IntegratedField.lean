/-
Green's formula turns the integrated weak equation into a pointwise equality of continuous functions.
-/
import PolarHeat.DensityTimeTests
import PolarHeat.ObservedLaplacian

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Diffusion
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

open Geometry Metric Real
variable (v : ProbabilityVolume E μ)

variable {l : StrongDual ℝ C(X,ℝ)} {A : ℝ → StrongDual ℝ C(X,ℝ)}
    (ev : Evolution (generator E X) l A) {t : ℝ}

variable {a b s : ℝ}
include v ev

theorem Evolution.smooth_field (hl : Positive l) (ht : 0 < t) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (field E μ A t) :=
  ((volume_smooth v).inv₀ (fun y => (mass_pos v y).ne')).mul (ev.smooth hl ht)

theorem Evolution.integrated (hl : Positive l) (ha : 0 < a) (hab : a ≤ b)
    (hs : s ∈ Set.Icc a b) {W : X → C(Set.Icc a b,ℝ)}
    (hw : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,C(Set.Icc a b,ℝ)) ∞ W)
    (e : ∀ y i, W y i = field E μ A (i:ℝ) y) :
    (fun y => field E μ A s y - field E μ A a y) =
      laplacian E (timeInt ⟨Set.projIcc a b hab,continuous_projIcc⟩ a s ∘ W) := by
  let L := timeInt (I:=Set.Icc a b) ⟨Set.projIcc a b hab,continuous_projIcc⟩ a s
  have hL := twice_smooth (L.contMDiff.comp hw)
  have hu := (ev.smooth_field v hl (ha.trans_le hs.1)).continuous
  have hv := (ev.smooth_field v hl ha).continuous
  apply density_ext v (hu.sub hv) hL.continuous_laplacian
  intro g
  have hh := ev.test_increment v hl ha hab hs hw.continuous e g
  rw [ev.density v hl (ha.trans_le hs.1),ev.density v hl ha,
    ← integral_sub (f:=fun y => field E μ A s y * g.val y)
      (g:=fun y => field E μ A a y * g.val y) (Walk.int (hu.mul g.val.continuous) μ)
      (Walk.int (hv.mul g.val.continuous) μ)] at hh
  simp only [Pi.sub_apply,sub_mul]
  refine hh.trans ?_
  have he := v.green hL (show Twice E g.val from g.property)
  exact he.trans (integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _))

end
end PolarHeat.Riemann.Diffusion
