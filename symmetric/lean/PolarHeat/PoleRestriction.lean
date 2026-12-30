/-
Construct all polar restriction laws using the connected transvection stabilizer at the pole.
-/
import PolarHeat.PolarRestriction
import PolarHeat.ExtendPolarEigen
import PolarHeat.IsotropyEquivalence
import PolarHeat.SmoothPolarExtension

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

variable {F : Submodule ℝ (TangentSpace 𝓘(ℝ,E) x)}
    [FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,E) x)]
    (hf : (R.pair h x).Flat F) [Fintype ((R.pair h x).Root F)]

open SymmetricPair Geometry PDE Harmonic Modes
variable {f g : C(X,ℝ)} {r : ℝ}

set_option maxHeartbeats 700000 in
theorem pole_restriction (s : Symmetric E X) :
    PolarRestriction E R.s x ((R.pair h x).roots hf) ((R.pair h x).periods hf)
      ((R.orbit h x).chart F) := by
  let q := R.orbit h x
  let d := R.metricRoots h x hf
  letI := d.discrete
  letI := d.full
  have ht : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ (q.chart F) :=
    (R.Exp_smooth h x).comp (contMDiff_iff_contDiff.mpr F.subtypeₗᵢ.contDiff)
  have hu {u : X → ℝ} (hc : Continuous u) (hi : PoleInvariant R.s x u) :
      FlatFunction ((R.pair h x).roots hf) ((R.pair h x).periods hf) (u ∘ q.chart F) := by
    have hj := (R.isotropy_iff h x hf hc).mp hi
    exact ⟨hc.comp ht.continuous,fun v z hz => congrArg u (q.period hf v z hz),hj.weyl hf⟩
  refine ⟨fun _ => hu,?_,?_,?_,?_,?_⟩
  · intro p hp
    obtain ⟨u,⟨hc,hj,he⟩,he'⟩ := q.descend hf hp.cont hp.periodic hp.weyl
    refine ⟨u,⟨hc,R.pole_of_rotation h x hj,he⟩,fun v hv => ?_⟩
    exact he' _ ⟨hv.1,(R.isotropy_iff h x hf hv.1).mp hv.2.1,hv.2.2⟩
  · intro u hc hi
    refine ⟨fun hd => contMDiff_iff_contDiff.mp (hd.comp ht),fun hs => ?_⟩
    letI := borel X
    haveI : BorelSpace X := ⟨rfl⟩
    letI := borel F
    haveI : BorelSpace F := ⟨rfl⟩
    obtain ⟨μ,K,k⟩ := s.kernel.1
    obtain ⟨ν,_,B,a⟩ := exists_average ((R.pair h x).periods hf)
    obtain ⟨n,hn⟩ := d.dimensions
    have hj := hu hc hi
    exact R.smooth_extension h x hf s k.volume a hn (f := ⟨u,hc⟩)
      ((R.isotropy_iff h x hf hc).mp hi) ⟨hs,hj.periodic,hj.weyl⟩
  · intro u hd hi
    have hc : Continuous u := by
      apply continuous_iff_continuousAt.mpr
      intro y
      obtain ⟨A,ha,he⟩ := hd.extend h y
      exact (ha.continuousAt.comp h.smooth.continuous.continuousAt).congr_of_eventuallyEq he
    have hj := (R.isotropy_iff h x hf hc).mp hi
    let M := R.pair h x
    exact ⟨hd.comp ht,R.angular_laplacian h x hf hd (fun A ha t =>
      hj ⟨_,M.fullK.path (M.K_path ha) t⟩)⟩
  · intro t p hp
    obtain ⟨u,⟨hs,hj,he,hu'⟩,hm⟩ := R.extend_eigen h x hf s hp
    exact ⟨u,⟨hs,R.pole_of_rotation h x hj,he,hu'⟩,fun v hv =>
      hm v ⟨hv.1,(R.isotropy_iff h x hf hv.1.continuous).mp hv.2.1,hv.2.2⟩⟩
  intro _ _ μ hv _ _ ν _ B a n hn
  exact ⟨a.jacobian_mass (R.central h x hf) n,fun u hc hi =>
    R.polar_integral h x hf s hv a hn (f := ⟨u,hc⟩) ((R.isotropy_iff h x hf hc).mp hi)⟩
end Reflections

end
end PolarHeat.Riemann
