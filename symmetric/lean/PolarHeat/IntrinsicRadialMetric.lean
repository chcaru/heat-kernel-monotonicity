/-
Realize the radial metric axioms for the constructed roots, including the uniform quadratic approximation at singular vectors.
-/
import PolarHeat.IntrinsicJacobi
import PolarHeat.DistanceLinearization
import PolarHeat.MaximalFlats
import PolarHeat.RadialMetric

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

theorem regular_open (u : F) (hu : JacobiFrame.Regular ((R.pair h x).roots hf) u) :
    Filter.map (R.Exp h x) (𝓝 (u:TangentSpace 𝓘(ℝ,E) x)) = 𝓝 (R.Exp h x u) := by
  let T := TangentSpace 𝓘(ℝ,E) x
  let A : T →ₗ[ℝ] T := (mfderiv 𝓘(ℝ,T) 𝓘(ℝ,E) (R.Exp h x) u).toLinearMap
  have ha : Function.Injective A := by
    apply (injective_iff_map_eq_zero _).mpr
    intro w hw
    obtain ⟨c,hc,hl⟩ := ((R.pair h x).frame hf).lower hu
    have hh := hl w
    rw [← R.jacobi h x hf u w] at hh
    change mfderiv 𝓘(ℝ,T) 𝓘(ℝ,E) (R.Exp h x) u w = 0 at hw
    rw [hw,norm_zero,zero_pow (by decide : 2 ≠ 0)] at hh
    by_contra hn
    exact (mul_pos hc (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn))).not_ge hh
  apply open_of_surjective ((R.Exp_smooth h x) u)
  exact (LinearMap.injective_iff_surjective (f := A)).mp ha

theorem distance_form (u : F) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ w in 𝓝 (0 : TangentSpace 𝓘(ℝ,E) x),
      |dist (R.Exp h x (u+w)) (R.Exp h x u)^2 - ((R.pair h x).frame hf).form u w| ≤
        ε*‖w‖^2 := by
  filter_upwards [distance_error ((R.Exp_smooth h x) u) he] with w hw
  rw [← R.jacobi h x hf u w]
  exact hw

def radialMetric : RadialMetric ((R.pair h x).roots hf)
    ((R.orbit h x).transvection hf) where
  J := (R.pair h x).frame hf
  endpoint := R.Exp h x
  flat _ := rfl
  rays := (R.orbit h x).rays hf
  openAt u hu U hU := by
    exact (R.regular_open h x hf u hu).ge (Filter.image_mem_map (m := R.Exp h x) hU)
  jacobi := R.distance_form h x hf
  conjugate _ _ hm := by
    obtain ⟨U,-,-,he⟩ := hm
    exact ⟨(R.orbit h x).move U,he⟩

end Reflections

end
end PolarHeat.Riemann
