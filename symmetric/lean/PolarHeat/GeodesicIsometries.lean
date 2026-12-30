/-
All metric geodesics are orbits of isometry groups with displacement bounded by their speed.
-/
import PolarHeat.GeodesicDetermination
import PolarHeat.UniqueVelocity
import PolarHeat.RealizedMetricRoots

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : X → H}

open Representation Representation.Full MatrixFlow

namespace Reflections

variable (R : Reflections E X) (h : Full E b)
    {x : X} {A B : H →L[ℝ] H}

variable [FiniteDimensional ℝ H] [CompactSpace X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable (x : X) (v : TangentSpace 𝓘(ℝ,E) x)

include R h

theorem homogeneous_ray {γ : ℝ → X} {d : ℝ} (hg : Geodesic d γ) :
    0 ≤ d ∧ ∃ U : ℝ → X ≃ᵢ X,
      (∀ y, U 0 y = y) ∧ (∀ u w y, U (u+w) y = U u (U w y)) ∧
      (∀ y u, dist y (U u y) ≤ |u| * d) ∧ ∀ u, U u (γ 0) = γ u := by
  let x := γ 0
  obtain ⟨w,hw⟩ := R.tangent_germ h x hg rfl
  have ha : γ 0 = R.Exp h x ((0:ℝ) • w) := by rw [zero_smul,R.Exp_zero]
  have hd := hg.speed_unique (R.geodesic h x w) ha hw
  have he := hg.determined (R.geodesic h x w) R.metric ha hw
  haveI : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,E) x) :=
    (inferInstance : FiniteDimensional ℝ E)
  obtain ⟨F,hv,hf⟩ := (R.pair h x).flat_through w
  haveI := (R.pair h x).root_finite hf
  letI : Fintype ((R.pair h x).Root F) := Fintype.ofFinite _
  let g := R.metricRoots h x hf
  let z : F := ⟨w,hv⟩
  refine ⟨hd.symm ▸ norm_nonneg _,fun u => g.T.shift (u • z),?_,?_,?_,?_⟩
  · intro y
    dsimp only
    rw [zero_smul,g.T.identity]
    rfl
  · intro u r y
    dsimp only
    rw [add_smul,g.T.add]
    rfl
  · intro y u
    rw [dist_comm,hd]
    exact (g.D.speed y (u • z)).trans_eq (by rw [norm_smul,Real.norm_eq_abs];rfl)
  intro u
  exact (g.D.at_pole (u • z)).trans (congrFun he u).symm

end Reflections

end
end PolarHeat.Riemann
